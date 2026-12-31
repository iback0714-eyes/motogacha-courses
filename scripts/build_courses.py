"""
reports/*.md 의 앱용 JSON 블록 + data/base-courses.json 을 합쳐 data/courses.json 생성.

- 코스 지점(start·waypoints·end) 좌표는 data/osm-geocode-cache.json(OpenStreetMap Nominatim 결과 캐시)을 먼저 조회한다.
  캐시에 없는 새 지점만 리포트 주소의 시·군·구·시·도 이름과 지점 이름으로 Nominatim에 묻는다(카카오 좌표는 입력으로 쓰지 않음).
  찾으면 coordSource "osm", 못 찾거나 보류(hold)된 지점은 기존 data/courses.json 좌표를 유지하고 coordSource "unmatched".
- 리포트 start·waypoints·end 에 lat·lon(OSM 지도에서 확인한 값)이 직접 적혀 있으면 Nominatim 호출·캐시 조회를 건너뛰고
  그 좌표를 쓰며 coordSource "osm-manual"로 기록한다(카카오 좌표는 적지 않는다).
- 장소(foods·cafes·lodgings)는 리포트 JSON 블록의 원문(name·address·category·hours·note)을 그대로 쓴다.
  카카오 로컬 API(키워드·주소 검색)는 호출하지 않으며 카카오 장소 ID·URL·좌표·카카오 place_name은 넣지 않는다.
  리포트 장소는 주소의 시·군·구가 코스 지점의 시·군·구와 같거나 인접할 때만 반영한다(좌표 필터 없음).
- foodZone·lodgingZone 중심 좌표는 카카오 장소 좌표 대신 코스 도착 지점(OSM 등) 좌표를 쓴다.
- 출발·도착 좌표를 못 찾은 코스는 넣지 않고 로그에 남김.
- 같은 id면 최신 리포트가 우선. addedAt(처음 들어온 날)은 기존 courses.json 값을 유지.
- courseKm 계산 기본값은 카카오모빌리티 길찾기(car_type=7)다. 좌표가 500m 넘게 바뀐 코스만 다시 계산한다.
  COURSEKM_MODE=estimate 이면 길찾기 대신 코스 지점 직선거리 합 × 1.35(정수 km)를 쓴다.
- KAKAO_REST_API_KEY는 길찾기(apis-navi.kakaomobility.com)에만 쓴다.
- 표준 라이브러리만 사용.
"""
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone, timedelta
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPORTS = ROOT / "reports"
BASE = ROOT / "data" / "base-courses.json"
OUT = ROOT / "data" / "courses.json"
CACHE = ROOT / "data" / "osm-geocode-cache.json"

MARKER = "<!-- motogacha-courses -->"
TIERS = {"ONE_HOUR", "THREE_HOURS", "OVERNIGHT"}
BADGE_TYPES = {"scenic100", "tourRoad", "nearbyTrail"}
MAX_WAYPOINTS = 2          # 카카오내비 경유지 3개 중 1개는 맛집 자리
MAX_SPREAD_KM = 150        # 한 코스 안의 지점이 출발점에서 이보다 멀면 잘못 찾은 것으로 봄
MIN_SPREAD_KM = 10         # 라이딩 코스의 지점 사이 직선거리 합이 이보다 짧으면 경고
CIRCULAR_KM = 0.05        # 출발과 도착이 이보다 가까우면 순환 코스로 봄 (50m)
RECALC_THRESHOLD_M = 500   # 코스 지점 중 하나라도 이보다 많이 움직이면 길찾기를 다시 계산
ATTRIBUTION = "© OpenStreetMap contributors"
NOMINATIM_ENDPOINT = "https://nominatim.openstreetmap.org/search"
NOMINATIM_UA = "MotoGachaCourses/1.0 (contact: iback0714@gmail.com)"
NOMINATIM_SLEEP = 1.1
COURSEKM_MODE = (os.environ.get("COURSEKM_MODE") or "directions").strip().lower()   # directions(기본) | estimate
ESTIMATE_FACTOR = 1.35     # COURSEKM_MODE=estimate: 코스 지점 직선거리 합 × 1.35
EXTRA_PLACE_KEYS = ("type", "reason", "attachedCourses", "nearestCourse", "courseKm", "park", "price", "source")
ROAD_ADDR_PATTERN = re.compile(r"(?:로|길|대로)\s*\d+(?:-\d+)?")   # '시·군 + 도로명 + 건물번호' 형식 확인용(경고만)
KST = timezone(timedelta(hours=9))

API_KEY = os.environ.get("KAKAO_REST_API_KEY", "").strip()
logs: list[str] = []


def log(msg: str) -> None:
    print(msg)
    logs.append(msg)


# ---------------- 주소 시·군·구 · 인접 판단 (10km 부착 필터) ----------------
# 카카오 좌표 없이 주소 문자열만으로 장소가 코스 지점과 같은/이웃 시·군·구인지 판단한다.
# SIGUNGU_ADJACENCY는 2013 KOSTAT 시군구 경계 GeoJSON에서 경계가 3km 이내로 맞닿은 시·군·구
# (교량·좁은 해협 포함)를 뽑아 2026 행정구역 명칭 기준(멀티구 도시는 시 단위, 군위군은 대구,
# 인천 영종구·제물포구, 전남광주통합특별시)으로 정리한 정적 표다.

PROVINCE_CANON = {
    "서울특별시": "서울", "서울": "서울", "부산광역시": "부산", "부산": "부산",
    "대구광역시": "대구", "대구": "대구", "인천광역시": "인천", "인천": "인천",
    "광주광역시": "전남광주", "광주": "전남광주", "대전광역시": "대전", "대전": "대전",
    "울산광역시": "울산", "울산": "울산", "세종특별자치시": "세종", "세종특별자치시": "세종", "세종시": "세종", "세종": "세종",
    "경기도": "경기", "경기": "경기", "강원특별자치도": "강원", "강원도": "강원", "강원": "강원",
    "충청북도": "충북", "충북": "충북", "충청남도": "충남", "충남": "충남",
    "전북특별자치도": "전북", "전라북도": "전북", "전북": "전북",
    "전남광주통합특별시": "전남광주", "전라남도": "전남광주", "전남": "전남광주",
    "경상북도": "경북", "경북": "경북", "경상남도": "경남", "경남": "경남",
    "제주특별자치도": "제주", "제주도": "제주", "제주": "제주",
}
MULTI_GU_CITIES = ("창원시", "청주시", "천안시", "전주시", "수원시", "성남시",
                   "용인시", "부천시", "고양시", "안산시", "안양시", "포항시")

_RAW_ADJACENCY = {
    "강원|강릉시": "강원|동해시,강원|양양군,강원|정선군,강원|평창군,강원|홍천군",
    "강원|고성군": "강원|속초시,강원|인제군",
    "강원|동해시": "강원|강릉시,강원|삼척시,강원|정선군",
    "강원|삼척시": "강원|동해시,강원|정선군,강원|태백시,경북|봉화군,경북|울진군",
    "강원|속초시": "강원|고성군,강원|양양군,강원|인제군",
    "강원|양구군": "강원|인제군,강원|춘천시,강원|화천군",
    "강원|양양군": "강원|강릉시,강원|속초시,강원|인제군,강원|홍천군",
    "강원|영월군": "강원|원주시,강원|정선군,강원|태백시,강원|평창군,강원|횡성군,경북|봉화군,경북|영주시,충북|단양군,충북|제천시",
    "강원|원주시": "강원|영월군,강원|횡성군,경기|양평군,경기|여주시,충북|제천시,충북|충주시",
    "강원|인제군": "강원|고성군,강원|속초시,강원|양구군,강원|양양군,강원|춘천시,강원|홍천군",
    "강원|정선군": "강원|강릉시,강원|동해시,강원|삼척시,강원|영월군,강원|태백시,강원|평창군",
    "강원|철원군": "강원|화천군,경기|연천군,경기|포천시",
    "강원|춘천시": "강원|양구군,강원|인제군,강원|홍천군,강원|화천군,경기|가평군",
    "강원|태백시": "강원|삼척시,강원|영월군,강원|정선군,경북|봉화군",
    "강원|평창군": "강원|강릉시,강원|영월군,강원|정선군,강원|홍천군,강원|횡성군",
    "강원|홍천군": "강원|강릉시,강원|양양군,강원|인제군,강원|춘천시,강원|평창군,강원|횡성군,경기|가평군,경기|양평군",
    "강원|화천군": "강원|양구군,강원|철원군,강원|춘천시,경기|가평군,경기|포천시",
    "강원|횡성군": "강원|영월군,강원|원주시,강원|평창군,강원|홍천군,경기|양평군",
    "경기|가평군": "강원|춘천시,강원|홍천군,강원|화천군,경기|남양주시,경기|양평군,경기|포천시",
    "경기|고양시": "경기|김포시,경기|양주시,경기|파주시,서울|강북구,서울|강서구,서울|도봉구,서울|마포구,서울|서대문구,서울|성북구,서울|양천구,서울|은평구,서울|종로구,인천|계양구",
    "경기|과천시": "경기|성남시,경기|안양시,경기|의왕시,서울|강남구,서울|관악구,서울|동작구,서울|서초구",
    "경기|광명시": "경기|부천시,경기|시흥시,경기|안산시,경기|안양시,서울|관악구,서울|구로구,서울|금천구",
    "경기|광주시": "경기|남양주시,경기|성남시,경기|양평군,경기|여주시,경기|용인시,경기|이천시,경기|하남시",
    "경기|구리시": "경기|남양주시,경기|하남시,서울|강동구,서울|광진구,서울|노원구,서울|동대문구,서울|송파구,서울|중랑구",
    "경기|군포시": "경기|수원시,경기|시흥시,경기|안산시,경기|안양시,경기|의왕시,경기|화성시",
    "경기|김포시": "경기|고양시,경기|파주시,서울|강서구,인천|강화군,인천|계양구,인천|제물포구",
    "경기|남양주시": "경기|가평군,경기|광주시,경기|구리시,경기|양평군,경기|의정부시,경기|포천시,경기|하남시,서울|강동구,서울|노원구,서울|중랑구",
    "경기|동두천시": "경기|양주시,경기|연천군,경기|포천시",
    "경기|부천시": "경기|광명시,경기|시흥시,서울|강서구,서울|구로구,서울|양천구,인천|계양구,인천|남동구,인천|부평구",
    "경기|성남시": "경기|과천시,경기|광주시,경기|수원시,경기|용인시,경기|의왕시,경기|하남시,서울|강남구,서울|서초구,서울|송파구",
    "경기|수원시": "경기|군포시,경기|성남시,경기|안산시,경기|오산시,경기|용인시,경기|의왕시,경기|화성시",
    "경기|시흥시": "경기|광명시,경기|군포시,경기|부천시,경기|안산시,경기|안양시,서울|구로구,인천|남동구,인천|부평구,인천|연수구",
    "경기|안산시": "경기|광명시,경기|군포시,경기|수원시,경기|시흥시,경기|안양시,경기|의왕시,경기|화성시",
    "경기|안성시": "경기|용인시,경기|이천시,경기|평택시,충남|천안시,충북|음성군,충북|진천군",
    "경기|안양시": "경기|과천시,경기|광명시,경기|군포시,경기|시흥시,경기|안산시,경기|의왕시,서울|관악구,서울|금천구",
    "경기|양주시": "경기|고양시,경기|동두천시,경기|연천군,경기|의정부시,경기|파주시,경기|포천시,서울|강북구,서울|도봉구,서울|은평구",
    "경기|양평군": "강원|원주시,강원|홍천군,강원|횡성군,경기|가평군,경기|광주시,경기|남양주시,경기|여주시,경기|하남시",
    "경기|여주시": "강원|원주시,경기|광주시,경기|양평군,경기|이천시,충북|음성군,충북|충주시",
    "경기|연천군": "강원|철원군,경기|동두천시,경기|양주시,경기|파주시,경기|포천시",
    "경기|오산시": "경기|수원시,경기|용인시,경기|평택시,경기|화성시",
    "경기|용인시": "경기|광주시,경기|성남시,경기|수원시,경기|안성시,경기|오산시,경기|의왕시,경기|이천시,경기|평택시,경기|화성시",
    "경기|의왕시": "경기|과천시,경기|군포시,경기|성남시,경기|수원시,경기|안산시,경기|안양시,경기|용인시,경기|화성시,서울|서초구",
    "경기|의정부시": "경기|남양주시,경기|양주시,경기|포천시,서울|강북구,서울|노원구,서울|도봉구",
    "경기|이천시": "경기|광주시,경기|안성시,경기|여주시,경기|용인시,충북|음성군",
    "경기|파주시": "경기|고양시,경기|김포시,경기|양주시,경기|연천군",
    "경기|평택시": "경기|안성시,경기|오산시,경기|용인시,경기|화성시,충남|아산시,충남|천안시",
    "경기|포천시": "강원|철원군,강원|화천군,경기|가평군,경기|남양주시,경기|동두천시,경기|양주시,경기|연천군,경기|의정부시",
    "경기|하남시": "경기|광주시,경기|구리시,경기|남양주시,경기|성남시,경기|양평군,서울|강남구,서울|강동구,서울|송파구",
    "경기|화성시": "경기|군포시,경기|수원시,경기|안산시,경기|오산시,경기|용인시,경기|의왕시,경기|평택시",
    "경남|거제시": "경남|통영시",
    "경남|거창군": "경남|산청군,경남|함양군,경남|합천군,경북|김천시,경북|성주군,전북|무주군,전북|장수군",
    "경남|고성군": "경남|사천시,경남|진주시,경남|창원시,경남|통영시",
    "경남|김해시": "경남|밀양시,경남|양산시,경남|창원시,부산|강서구,부산|북구",
    "경남|남해군": "경남|사천시,경남|하동군",
    "경남|밀양시": "경남|김해시,경남|양산시,경남|창녕군,경남|창원시,경북|청도군,울산|울주군",
    "경남|사천시": "경남|고성군,경남|남해군,경남|진주시,경남|하동군",
    "경남|산청군": "경남|거창군,경남|의령군,경남|진주시,경남|하동군,경남|함양군,경남|합천군",
    "경남|양산시": "경남|김해시,경남|밀양시,부산|금정구,부산|기장군,부산|북구,울산|울주군",
    "경남|의령군": "경남|산청군,경남|진주시,경남|창녕군,경남|함안군,경남|합천군",
    "경남|진주시": "경남|고성군,경남|사천시,경남|산청군,경남|의령군,경남|창원시,경남|하동군,경남|함안군",
    "경남|창녕군": "경남|밀양시,경남|의령군,경남|창원시,경남|함안군,경남|합천군,경북|고령군,경북|청도군,대구|달성군",
    "경남|창원시": "경남|고성군,경남|김해시,경남|밀양시,경남|진주시,경남|창녕군,경남|함안군,부산|강서구",
    "경남|통영시": "경남|거제시,경남|고성군",
    "경남|하동군": "경남|남해군,경남|사천시,경남|산청군,경남|진주시,경남|함양군,전남광주|광양시,전남광주|구례군,전북|남원시",
    "경남|함안군": "경남|의령군,경남|진주시,경남|창녕군,경남|창원시",
    "경남|함양군": "경남|거창군,경남|산청군,경남|하동군,전북|남원시,전북|장수군",
    "경남|합천군": "경남|거창군,경남|산청군,경남|의령군,경남|창녕군,경북|고령군,경북|김천시,경북|성주군,대구|달성군",
    "경북|경산시": "경북|영천시,경북|청도군,대구|달성군,대구|동구,대구|수성구",
    "경북|경주시": "경북|영천시,경북|청도군,경북|포항시,울산|북구,울산|울주군",
    "경북|고령군": "경남|창녕군,경남|합천군,경북|성주군,대구|달서구,대구|달성군",
    "경북|구미시": "경북|김천시,경북|상주시,경북|의성군,경북|칠곡군,대구|군위군",
    "경북|김천시": "경남|거창군,경남|합천군,경북|구미시,경북|상주시,경북|성주군,경북|칠곡군,전북|무주군,충북|영동군",
    "경북|문경시": "경북|상주시,경북|예천군,충북|괴산군,충북|단양군,충북|제천시,충북|충주시",
    "경북|봉화군": "강원|삼척시,강원|영월군,강원|태백시,경북|안동시,경북|영양군,경북|영주시,경북|울진군",
    "경북|상주시": "경북|구미시,경북|김천시,경북|문경시,경북|예천군,경북|의성군,충북|괴산군,충북|보은군,충북|영동군,충북|옥천군",
    "경북|성주군": "경남|거창군,경남|합천군,경북|고령군,경북|김천시,경북|칠곡군,대구|달성군",
    "경북|안동시": "경북|봉화군,경북|영양군,경북|영주시,경북|예천군,경북|의성군,경북|청송군",
    "경북|영덕군": "경북|영양군,경북|울진군,경북|청송군,경북|포항시",
    "경북|영양군": "경북|봉화군,경북|안동시,경북|영덕군,경북|울진군,경북|청송군",
    "경북|영주시": "강원|영월군,경북|봉화군,경북|안동시,경북|예천군,충북|단양군",
    "경북|영천시": "경북|경산시,경북|경주시,경북|청도군,경북|청송군,경북|포항시,대구|군위군,대구|동구",
    "경북|예천군": "경북|문경시,경북|상주시,경북|안동시,경북|영주시,경북|의성군,충북|단양군",
    "경북|울진군": "강원|삼척시,경북|봉화군,경북|영덕군,경북|영양군",
    "경북|의성군": "경북|구미시,경북|상주시,경북|안동시,경북|예천군,경북|청송군,대구|군위군",
    "경북|청도군": "경남|밀양시,경남|창녕군,경북|경산시,경북|경주시,경북|영천시,대구|달성군,울산|울주군",
    "경북|청송군": "경북|안동시,경북|영덕군,경북|영양군,경북|영천시,경북|의성군,경북|포항시,대구|군위군",
    "경북|칠곡군": "경북|구미시,경북|김천시,경북|성주군,대구|군위군,대구|달서구,대구|달성군,대구|동구,대구|북구,대구|서구",
    "경북|포항시": "경북|경주시,경북|영덕군,경북|영천시,경북|청송군",
    "대구|군위군": "경북|구미시,경북|영천시,경북|의성군,경북|청송군,경북|칠곡군,대구|동구",
    "대구|남구": "대구|달서구,대구|달성군,대구|동구,대구|북구,대구|서구,대구|수성구,대구|중구",
    "대구|달서구": "경북|고령군,경북|칠곡군,대구|남구,대구|달성군,대구|북구,대구|서구,대구|수성구,대구|중구",
    "대구|달성군": "경남|창녕군,경남|합천군,경북|경산시,경북|고령군,경북|성주군,경북|청도군,경북|칠곡군,대구|남구,대구|달서구,대구|북구,대구|서구,대구|수성구",
    "대구|동구": "경북|경산시,경북|영천시,경북|칠곡군,대구|군위군,대구|남구,대구|북구,대구|수성구,대구|중구",
    "대구|북구": "경북|칠곡군,대구|남구,대구|달서구,대구|달성군,대구|동구,대구|서구,대구|수성구,대구|중구",
    "대구|서구": "경북|칠곡군,대구|남구,대구|달서구,대구|달성군,대구|북구,대구|중구",
    "대구|수성구": "경북|경산시,대구|남구,대구|달서구,대구|달성군,대구|동구,대구|북구,대구|중구",
    "대구|중구": "대구|남구,대구|달서구,대구|동구,대구|북구,대구|서구,대구|수성구",
    "대전|대덕구": "대전|동구,대전|서구,대전|유성구,대전|중구,충북|보은군,충북|청주시",
    "대전|동구": "대전|대덕구,대전|서구,대전|중구,충남|금산군,충북|보은군,충북|옥천군,충북|청주시",
    "대전|서구": "대전|대덕구,대전|동구,대전|유성구,대전|중구,충남|계룡시,충남|금산군,충남|논산시",
    "대전|유성구": "대전|대덕구,대전|서구,대전|중구,세종|세종,충남|계룡시,충남|공주시,충남|논산시,충북|청주시",
    "대전|중구": "대전|대덕구,대전|동구,대전|서구,대전|유성구,충남|금산군",
    "부산|강서구": "경남|김해시,경남|창원시,부산|북구,부산|사상구,부산|사하구",
    "부산|금정구": "경남|양산시,부산|기장군,부산|동래구,부산|북구,부산|수영구,부산|해운대구",
    "부산|기장군": "경남|양산시,부산|금정구,부산|해운대구,울산|울주군",
    "부산|남구": "부산|동구,부산|부산진구,부산|수영구,부산|연제구,부산|영도구,부산|중구,부산|해운대구",
    "부산|동구": "부산|남구,부산|부산진구,부산|사상구,부산|사하구,부산|서구,부산|연제구,부산|영도구,부산|중구",
    "부산|동래구": "부산|금정구,부산|부산진구,부산|북구,부산|사상구,부산|수영구,부산|연제구,부산|해운대구",
    "부산|부산진구": "부산|남구,부산|동구,부산|동래구,부산|북구,부산|사상구,부산|사하구,부산|서구,부산|수영구,부산|연제구,부산|중구",
    "부산|북구": "경남|김해시,경남|양산시,부산|강서구,부산|금정구,부산|동래구,부산|부산진구,부산|사상구,부산|연제구",
    "부산|사상구": "부산|강서구,부산|동구,부산|동래구,부산|부산진구,부산|북구,부산|사하구,부산|서구,부산|중구",
    "부산|사하구": "부산|강서구,부산|동구,부산|부산진구,부산|사상구,부산|서구,부산|영도구,부산|중구",
    "부산|서구": "부산|동구,부산|부산진구,부산|사상구,부산|사하구,부산|영도구,부산|중구",
    "부산|수영구": "부산|금정구,부산|남구,부산|동래구,부산|부산진구,부산|연제구,부산|해운대구",
    "부산|연제구": "부산|남구,부산|동구,부산|동래구,부산|부산진구,부산|북구,부산|수영구,부산|해운대구",
    "부산|영도구": "부산|남구,부산|동구,부산|사하구,부산|서구,부산|중구",
    "부산|중구": "부산|남구,부산|동구,부산|부산진구,부산|사상구,부산|사하구,부산|서구,부산|영도구",
    "부산|해운대구": "부산|금정구,부산|기장군,부산|남구,부산|동래구,부산|수영구,부산|연제구",
    "서울|강남구": "경기|과천시,경기|성남시,경기|하남시,서울|광진구,서울|서초구,서울|성동구,서울|송파구,서울|용산구,서울|중구",
    "서울|강동구": "경기|구리시,경기|남양주시,경기|하남시,서울|광진구,서울|송파구,서울|중랑구",
    "서울|강북구": "경기|고양시,경기|양주시,경기|의정부시,서울|노원구,서울|도봉구,서울|동대문구,서울|성북구,서울|은평구,서울|종로구,서울|중랑구",
    "서울|강서구": "경기|고양시,경기|김포시,경기|부천시,서울|구로구,서울|마포구,서울|양천구,서울|영등포구,인천|계양구,인천|부평구",
    "서울|관악구": "경기|과천시,경기|광명시,경기|안양시,서울|구로구,서울|금천구,서울|동작구,서울|서초구,서울|영등포구,서울|용산구",
    "서울|광진구": "경기|구리시,서울|강남구,서울|강동구,서울|동대문구,서울|성동구,서울|송파구,서울|중랑구",
    "서울|구로구": "경기|광명시,경기|부천시,경기|시흥시,서울|강서구,서울|관악구,서울|금천구,서울|동작구,서울|양천구,서울|영등포구",
    "서울|금천구": "경기|광명시,경기|안양시,서울|관악구,서울|구로구,서울|동작구,서울|영등포구",
    "서울|노원구": "경기|구리시,경기|남양주시,경기|의정부시,서울|강북구,서울|도봉구,서울|동대문구,서울|성북구,서울|중랑구",
    "서울|도봉구": "경기|고양시,경기|양주시,경기|의정부시,서울|강북구,서울|노원구,서울|성북구",
    "서울|동대문구": "경기|구리시,서울|강북구,서울|광진구,서울|노원구,서울|성동구,서울|성북구,서울|종로구,서울|중구,서울|중랑구",
    "서울|동작구": "경기|과천시,서울|관악구,서울|구로구,서울|금천구,서울|마포구,서울|서초구,서울|영등포구,서울|용산구",
    "서울|마포구": "경기|고양시,서울|강서구,서울|동작구,서울|서대문구,서울|양천구,서울|영등포구,서울|용산구,서울|은평구,서울|종로구,서울|중구",
    "서울|서대문구": "경기|고양시,서울|마포구,서울|영등포구,서울|용산구,서울|은평구,서울|종로구,서울|중구",
    "서울|서초구": "경기|과천시,경기|성남시,경기|의왕시,서울|강남구,서울|관악구,서울|동작구,서울|성동구,서울|송파구,서울|용산구,서울|중구",
    "서울|성동구": "서울|강남구,서울|광진구,서울|동대문구,서울|서초구,서울|성북구,서울|송파구,서울|용산구,서울|종로구,서울|중구,서울|중랑구",
    "서울|성북구": "경기|고양시,서울|강북구,서울|노원구,서울|도봉구,서울|동대문구,서울|성동구,서울|은평구,서울|종로구,서울|중구,서울|중랑구",
    "서울|송파구": "경기|구리시,경기|성남시,경기|하남시,서울|강남구,서울|강동구,서울|광진구,서울|서초구,서울|성동구",
    "서울|양천구": "경기|고양시,경기|부천시,서울|강서구,서울|구로구,서울|마포구,서울|영등포구",
    "서울|영등포구": "서울|강서구,서울|관악구,서울|구로구,서울|금천구,서울|동작구,서울|마포구,서울|서대문구,서울|양천구,서울|용산구",
    "서울|용산구": "서울|강남구,서울|관악구,서울|동작구,서울|마포구,서울|서대문구,서울|서초구,서울|성동구,서울|영등포구,서울|종로구,서울|중구",
    "서울|은평구": "경기|고양시,경기|양주시,서울|강북구,서울|마포구,서울|서대문구,서울|성북구,서울|종로구",
    "서울|종로구": "경기|고양시,서울|강북구,서울|동대문구,서울|마포구,서울|서대문구,서울|성동구,서울|성북구,서울|용산구,서울|은평구,서울|중구",
    "서울|중구": "서울|강남구,서울|동대문구,서울|마포구,서울|서대문구,서울|서초구,서울|성동구,서울|성북구,서울|용산구,서울|종로구",
    "서울|중랑구": "경기|구리시,경기|남양주시,서울|강동구,서울|강북구,서울|광진구,서울|노원구,서울|동대문구,서울|성동구,서울|성북구",
    "세종|세종": "대전|유성구,충남|공주시,충남|천안시,충북|청주시",
    "울산|남구": "울산|동구,울산|북구,울산|울주군,울산|중구",
    "울산|동구": "울산|남구,울산|북구",
    "울산|북구": "경북|경주시,울산|남구,울산|동구,울산|울주군,울산|중구",
    "울산|울주군": "경남|밀양시,경남|양산시,경북|경주시,경북|청도군,부산|기장군,울산|남구,울산|북구,울산|중구",
    "울산|중구": "울산|남구,울산|북구,울산|울주군",
    "인천|강화군": "경기|김포시",
    "인천|계양구": "경기|고양시,경기|김포시,경기|부천시,서울|강서구,인천|부평구,인천|제물포구",
    "인천|남구": "인천|남동구,인천|부평구,인천|연수구,인천|영종구,인천|제물포구",
    "인천|남동구": "경기|부천시,경기|시흥시,인천|남구,인천|부평구,인천|연수구,인천|제물포구",
    "인천|부평구": "경기|부천시,경기|시흥시,서울|강서구,인천|계양구,인천|남구,인천|남동구,인천|제물포구",
    "인천|연수구": "경기|시흥시,인천|남구,인천|남동구,인천|영종구,인천|제물포구",
    "인천|영종구": "인천|남구,인천|연수구,인천|옹진군,인천|제물포구",
    "인천|옹진군": "인천|영종구,인천|제물포구",
    "인천|제물포구": "경기|김포시,인천|계양구,인천|남구,인천|남동구,인천|부평구,인천|연수구,인천|영종구,인천|옹진군",
    "전남광주|강진군": "전남광주|영암군,전남광주|완도군,전남광주|장흥군,전남광주|해남군",
    "전남광주|고흥군": "전남광주|보성군,전남광주|여수시",
    "전남광주|곡성군": "전남광주|구례군,전남광주|담양군,전남광주|순천시,전남광주|화순군,전북|남원시,전북|순창군",
    "전남광주|광산구": "전남광주|나주시,전남광주|남구,전남광주|북구,전남광주|서구,전남광주|장성군,전남광주|함평군",
    "전남광주|광양시": "경남|하동군,전남광주|구례군,전남광주|순천시,전남광주|여수시",
    "전남광주|구례군": "경남|하동군,전남광주|곡성군,전남광주|광양시,전남광주|순천시,전북|남원시",
    "전남광주|나주시": "전남광주|광산구,전남광주|남구,전남광주|무안군,전남광주|영암군,전남광주|장흥군,전남광주|함평군,전남광주|화순군",
    "전남광주|남구": "전남광주|광산구,전남광주|나주시,전남광주|동구,전남광주|북구,전남광주|서구,전남광주|화순군",
    "전남광주|담양군": "전남광주|곡성군,전남광주|동구,전남광주|북구,전남광주|장성군,전남광주|화순군,전북|순창군",
    "전남광주|동구": "전남광주|남구,전남광주|담양군,전남광주|북구,전남광주|서구,전남광주|화순군",
    "전남광주|목포시": "전남광주|무안군,전남광주|신안군,전남광주|영암군",
    "전남광주|무안군": "전남광주|나주시,전남광주|목포시,전남광주|신안군,전남광주|영암군,전남광주|함평군",
    "전남광주|보성군": "전남광주|고흥군,전남광주|순천시,전남광주|장흥군,전남광주|화순군",
    "전남광주|북구": "전남광주|광산구,전남광주|남구,전남광주|담양군,전남광주|동구,전남광주|서구,전남광주|장성군,전남광주|화순군",
    "전남광주|서구": "전남광주|광산구,전남광주|남구,전남광주|동구,전남광주|북구",
    "전남광주|순천시": "전남광주|곡성군,전남광주|광양시,전남광주|구례군,전남광주|보성군,전남광주|여수시,전남광주|화순군",
    "전남광주|신안군": "전남광주|목포시,전남광주|무안군",
    "전남광주|여수시": "전남광주|고흥군,전남광주|광양시,전남광주|순천시",
    "전남광주|영광군": "전남광주|장성군,전남광주|함평군,전북|고창군",
    "전남광주|영암군": "전남광주|강진군,전남광주|나주시,전남광주|목포시,전남광주|무안군,전남광주|장흥군,전남광주|해남군,전남광주|화순군",
    "전남광주|완도군": "전남광주|강진군,전남광주|장흥군,전남광주|해남군",
    "전남광주|장성군": "전남광주|광산구,전남광주|담양군,전남광주|북구,전남광주|영광군,전남광주|함평군,전북|고창군,전북|순창군,전북|정읍시",
    "전남광주|장흥군": "전남광주|강진군,전남광주|나주시,전남광주|보성군,전남광주|영암군,전남광주|완도군,전남광주|화순군",
    "전남광주|진도군": "전남광주|해남군",
    "전남광주|함평군": "전남광주|광산구,전남광주|나주시,전남광주|무안군,전남광주|영광군,전남광주|장성군",
    "전남광주|해남군": "전남광주|강진군,전남광주|영암군,전남광주|완도군,전남광주|진도군",
    "전남광주|화순군": "전남광주|곡성군,전남광주|나주시,전남광주|남구,전남광주|담양군,전남광주|동구,전남광주|보성군,전남광주|북구,전남광주|순천시,전남광주|영암군,전남광주|장흥군",
    "전북|고창군": "전남광주|영광군,전남광주|장성군,전북|부안군,전북|정읍시",
    "전북|군산시": "전북|김제시,전북|익산시,충남|부여군,충남|서천군",
    "전북|김제시": "전북|군산시,전북|부안군,전북|완주군,전북|익산시,전북|전주시,전북|정읍시",
    "전북|남원시": "경남|하동군,경남|함양군,전남광주|곡성군,전남광주|구례군,전북|순창군,전북|임실군,전북|장수군",
    "전북|무주군": "경남|거창군,경북|김천시,전북|장수군,전북|진안군,충남|금산군,충북|영동군",
    "전북|부안군": "전북|고창군,전북|김제시,전북|정읍시",
    "전북|순창군": "전남광주|곡성군,전남광주|담양군,전남광주|장성군,전북|남원시,전북|임실군,전북|정읍시",
    "전북|완주군": "전북|김제시,전북|익산시,전북|임실군,전북|전주시,전북|정읍시,전북|진안군,충남|금산군,충남|논산시",
    "전북|익산시": "전북|군산시,전북|김제시,전북|완주군,전북|전주시,충남|논산시,충남|부여군,충남|서천군",
    "전북|임실군": "전북|남원시,전북|순창군,전북|완주군,전북|장수군,전북|정읍시,전북|진안군",
    "전북|장수군": "경남|거창군,경남|함양군,전북|남원시,전북|무주군,전북|임실군,전북|진안군",
    "전북|전주시": "전북|김제시,전북|완주군,전북|익산시",
    "전북|정읍시": "전남광주|장성군,전북|고창군,전북|김제시,전북|부안군,전북|순창군,전북|완주군,전북|임실군",
    "전북|진안군": "전북|무주군,전북|완주군,전북|임실군,전북|장수군,충남|금산군",
    "제주|서귀포시": "제주|제주시",
    "제주|제주시": "제주|서귀포시",
    "충남|계룡시": "대전|서구,대전|유성구,충남|공주시,충남|논산시",
    "충남|공주시": "대전|유성구,세종|세종,충남|계룡시,충남|논산시,충남|부여군,충남|아산시,충남|예산군,충남|천안시,충남|청양군",
    "충남|금산군": "대전|동구,대전|서구,대전|중구,전북|무주군,전북|완주군,전북|진안군,충남|논산시,충북|영동군,충북|옥천군",
    "충남|논산시": "대전|서구,대전|유성구,전북|완주군,전북|익산시,충남|계룡시,충남|공주시,충남|금산군,충남|부여군",
    "충남|당진시": "충남|서산시,충남|아산시,충남|예산군",
    "충남|보령시": "충남|부여군,충남|서천군,충남|청양군,충남|태안군,충남|홍성군",
    "충남|부여군": "전북|군산시,전북|익산시,충남|공주시,충남|논산시,충남|보령시,충남|서천군,충남|청양군",
    "충남|서산시": "충남|당진시,충남|예산군,충남|태안군,충남|홍성군",
    "충남|서천군": "전북|군산시,전북|익산시,충남|보령시,충남|부여군",
    "충남|아산시": "경기|평택시,충남|공주시,충남|당진시,충남|예산군,충남|천안시",
    "충남|예산군": "충남|공주시,충남|당진시,충남|서산시,충남|아산시,충남|청양군,충남|홍성군",
    "충남|천안시": "경기|안성시,경기|평택시,세종|세종,충남|공주시,충남|아산시,충북|진천군,충북|청주시",
    "충남|청양군": "충남|공주시,충남|보령시,충남|부여군,충남|예산군,충남|홍성군",
    "충남|태안군": "충남|보령시,충남|서산시",
    "충남|홍성군": "충남|보령시,충남|서산시,충남|예산군,충남|청양군",
    "충북|괴산군": "경북|문경시,경북|상주시,충북|보은군,충북|음성군,충북|제천시,충북|증평군,충북|청주시,충북|충주시",
    "충북|단양군": "강원|영월군,경북|문경시,경북|영주시,경북|예천군,충북|제천시",
    "충북|보은군": "경북|상주시,대전|대덕구,대전|동구,충북|괴산군,충북|옥천군,충북|청주시",
    "충북|영동군": "경북|김천시,경북|상주시,전북|무주군,충남|금산군,충북|옥천군",
    "충북|옥천군": "경북|상주시,대전|동구,충남|금산군,충북|보은군,충북|영동군",
    "충북|음성군": "경기|안성시,경기|여주시,경기|이천시,충북|괴산군,충북|증평군,충북|진천군,충북|충주시",
    "충북|제천시": "강원|영월군,강원|원주시,경북|문경시,충북|괴산군,충북|단양군,충북|충주시",
    "충북|증평군": "충북|괴산군,충북|음성군,충북|진천군,충북|청주시",
    "충북|진천군": "경기|안성시,충남|천안시,충북|음성군,충북|증평군,충북|청주시",
    "충북|청주시": "대전|대덕구,대전|동구,대전|유성구,세종|세종,충남|천안시,충북|괴산군,충북|보은군,충북|증평군,충북|진천군",
    "충북|충주시": "강원|원주시,경기|여주시,경북|문경시,충북|괴산군,충북|음성군,충북|제천시",
}
SIGUNGU_ADJACENCY: dict[str, set[str]] = {
    k: set(("".join(v) if isinstance(v, tuple) else v).split(","))
    for k, v in _RAW_ADJACENCY.items()
}


def parse_region(address: str | None) -> tuple[str, str] | None:
    """주소 문자열 → (정규화 시·도, 시·군·구). 시·군·구를 못 읽으면 None."""
    toks = (address or "").split()
    if len(toks) < 2:
        return None
    sido = PROVINCE_CANON.get(toks[0], toks[0])
    if sido == "세종":
        return ("세종", "세종")
    sg = toks[1]
    if not (sg.endswith(("시", "군", "구")) and not sg.endswith(("동", "가", "리"))):
        return None
    for city in MULTI_GU_CITIES:
        if sg.startswith(city):
            sg = city
            break
    if sg == "군위군":
        sido = "대구"   # 2023-07 대구광역시 편입
    return (sido, sg)


def is_same_or_adjacent_region(place_address: str | None, point_addresses: list[str]) -> bool:
    """장소 주소의 시·군·구가 코스 지점 주소 중 하나와 같거나 인접(이웃)인지."""
    pr = parse_region(place_address)
    if not pr:
        return False
    pk = f"{pr[0]}|{pr[1]}"
    neighbors = SIGUNGU_ADJACENCY.get(pk, set())
    for pa in point_addresses:
        rr = parse_region(pa)
        if not rr:
            continue
        qk = f"{rr[0]}|{rr[1]}"
        if pk == qk or qk in neighbors:
            return True
    return False


# ---------------- OSM(Nominatim) 코스 지점 좌표 ----------------
# 카카오 좌표는 Nominatim 입력으로 절대 넘기지 않는다. 질의에는 리포트 주소에 적힌 이름과 시·군·구·시·도만 쓴다.

PROV_VARIANTS = {
    "강원": ["강원", "강원도", "강원특별자치도"],
    "강원특별자치도": ["강원", "강원도", "강원특별자치도"],
    "경기": ["경기", "경기도"],
    "경남": ["경남", "경상남도"],
    "경북": ["경북", "경상북도"],
    "광주": ["광주", "광주광역시"],
    "대구": ["대구", "대구광역시"],
    "대전": ["대전", "대전광역시"],
    "부산": ["부산", "부산광역시"],
    "서울": ["서울", "서울특별시"],
    "세종특별자치시": ["세종", "세종특별자치시"],
    "울산": ["울산", "울산광역시"],
    "인천": ["인천", "인천광역시"],
    "전남": ["전남", "전라남도", "전남광주통합특별시"],
    "전남광주통합특별시": ["전남", "전라남도", "전남광주통합특별시"],
    "전북": ["전북", "전라북도", "전북특별자치도"],
    "전북특별자치도": ["전북", "전라북도", "전북특별자치도"],
    "제주": ["제주", "제주도", "제주특별자치도"],
    "제주특별자치도": ["제주", "제주도", "제주특별자치도"],
    "충남": ["충남", "충청남도"],
    "충북": ["충북", "충청북도"],
}

_osm_cache: dict | None = None


def now_iso() -> str:
    return datetime.now(KST).isoformat(timespec="seconds")


def load_osm_cache() -> dict:
    global _osm_cache
    if _osm_cache is None:
        try:
            _osm_cache = json.loads(CACHE.read_text(encoding="utf-8"))
        except FileNotFoundError:
            log(f"  ! OSM 캐시 파일 없음: {CACHE.name} — 새 지점은 Nominatim에 직접 묻습니다")
            _osm_cache = {"meta": {"createdAt": now_iso(), "lastRequestAt": 0, "requests": 0}, "queries": {}}
        if not isinstance(_osm_cache, dict):
            _osm_cache = {}
        _osm_cache.setdefault("meta", {})
        _osm_cache.setdefault("queries", {})
    return _osm_cache


def save_osm_cache() -> None:
    if _osm_cache is not None:
        CACHE.write_text(json.dumps(_osm_cache, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")


def hold_keys(cache: dict) -> set:
    """보류(hold) 지점: (courseId, kind, name). 캐시 결과를 채택하지 않고 기존 좌표를 유지한다."""
    keys = set()
    holds = cache.get("holds") or {}
    for group in ("over_1km", "other"):
        for h in holds.get(group) or []:
            keys.add((h.get("courseId"), h.get("kind"), h.get("name")))
    return keys


def parse_address(address: str) -> tuple[str, list[str], str]:
    """리포트 도로명 주소 → (시·도, [시·군·구], 읍·면)."""
    toks = (address or "").split()
    if not toks:
        return "", [], ""
    prov = toks[0]
    admin: list[str] = []
    em = ""
    i = 1
    if prov == "세종특별자치시":
        admin.append(prov)
    while i < len(toks) and toks[i].endswith(("시", "군", "구")) and not toks[i].endswith(("동", "가", "리")):
        admin.append(toks[i])
        i += 1
    if i < len(toks) and toks[i].endswith(("읍", "면")):
        em = toks[i]
    return prov, admin, em


def osm_candidates(point: dict) -> list[str]:
    """질의 후보: 리포트 주소의 시·군·구 → 시·군·구+읍·면 → 시·도 → 이름 단독."""
    name = point["name"]
    admin = point["admin"]
    em = point["em"]
    prov = point["prov"]
    names = [name]
    stripped = re.sub(r"\s*\([^)]*\)\s*", " ", name).strip()
    if stripped and stripped != name:
        names.append(stripped)
    out = []
    if admin:
        sg = " ".join(admin)
        for n in names:
            out.append(f"{n}, {sg}")
            if em:
                out.append(f"{n}, {sg} {em}")
    if prov:
        for n in names:
            out.append(f"{n}, {prov}")
    for n in names:
        out.append(n)
    seen, res = set(), []
    for q in out:
        if q not in seen:
            seen.add(q)
            res.append(q)
    return res


def norm_osm(s: str) -> str:
    s = re.sub(r"\([^)]*\)|\[[^\]]*\]", "", s or "")
    s = s.lower()
    s = re.sub(r"[\s·.ㆍ,\-]+", "", s)
    return s


def name_ok_osm(point_name: str, display_name: str) -> bool:
    """OSM 결과 이름이 지점 이름과 같은 대상인지 느슨하되 명백히 다른 곳은 거른다."""
    first = (display_name or "").split(",")[0]
    a, b = norm_osm(point_name), norm_osm(first)
    if not a or not b:
        return False
    if a in b or b in a:
        return True
    toks = [t for t in re.split(r"\s+", re.sub(r"\([^)]*\)", "", point_name or "")) if t]
    b_nospace = re.sub(r"\s+", "", first)
    return bool(toks) and all(t in b_nospace for t in toks)


def valid_osm(hit: dict, point: dict) -> bool:
    dn = hit.get("display_name") or ""
    if not dn:
        return False
    for tok in point["admin"]:
        if tok not in dn:
            return False
    variants = PROV_VARIANTS.get(point["prov"], [point["prov"]])
    if point["prov"] and not any(v in dn for v in variants):
        return False
    return name_ok_osm(point["name"], dn)


def http_search_nominatim(query: str, cache: dict) -> dict:
    """전역 1.1초 간격·고유 User-Agent·429/5xx 백오프로 Nominatim 1회 요청."""
    meta = cache.setdefault("meta", {})
    last = float(meta.get("lastRequestAt") or 0)
    wait = NOMINATIM_SLEEP - (time.time() - last)
    if wait > 0:
        time.sleep(wait)
    url = NOMINATIM_ENDPOINT + "?" + urllib.parse.urlencode({
        "q": query, "format": "jsonv2", "countrycodes": "kr",
        "accept-language": "ko", "limit": 1,
    })
    backoffs = [5, 15, 45]
    for attempt in range(len(backoffs) + 1):
        req = urllib.request.Request(url, headers={"User-Agent": NOMINATIM_UA})
        try:
            with urllib.request.urlopen(req, timeout=25) as r:
                data = json.load(r)
            meta["lastRequestAt"] = time.time()
            meta["requests"] = int(meta.get("requests") or 0) + 1
            return {"ok": True, "result": data[0] if data else None}
        except urllib.error.HTTPError as e:
            meta["lastRequestAt"] = time.time()
            if e.code in (429, 500, 502, 503, 504) and attempt < len(backoffs):
                time.sleep(backoffs[attempt])
                meta["lastRequestAt"] = time.time()
                continue
            return {"ok": False, "error": f"HTTP {e.code}"}
        except Exception as e:  # noqa: BLE001
            meta["lastRequestAt"] = time.time()
            if attempt < len(backoffs):
                time.sleep(backoffs[attempt])
                meta["lastRequestAt"] = time.time()
                continue
            return {"ok": False, "error": repr(e)}
    return {"ok": False, "error": "failed"}


def osm_lookup(name: str, address: str | None, cache: dict) -> tuple[str, float | None, float | None]:
    """(coordSource, lat, lon). 캐시 우선, 캐시에 없는 질의만 Nominatim 호출."""
    prov, admin, em = parse_address(address or "")
    point = {"name": name, "prov": prov, "admin": admin, "em": em}
    cands = osm_candidates(point)
    qs = cache.setdefault("queries", {})
    for q in cands:
        e = qs.get(q)
        if not e or not e.get("ok") or not e.get("result"):
            continue
        if e.get("hold_over_1km") or e.get("hold"):
            continue
        if valid_osm(e["result"], point):
            return "osm", float(e["result"]["lat"]), float(e["result"]["lon"])
    for q in cands:
        if q in qs:
            continue
        r = http_search_nominatim(q, cache)
        qs[q] = {"ts": now_iso(), **r}
        save_osm_cache()
        e = qs[q]
        if e.get("ok") and e.get("result") and valid_osm(e["result"], point):
            return "osm", float(e["result"]["lat"]), float(e["result"]["lon"])
    return "unmatched", None, None


def dist_km(a: tuple[float, float], b: tuple[float, float]) -> float:
    r = 6371.0
    dlat = math.radians(b[0] - a[0])
    dlon = math.radians(b[1] - a[1])
    h = math.sin(dlat / 2) ** 2 + math.cos(math.radians(a[0])) * math.cos(math.radians(b[0])) * math.sin(dlon / 2) ** 2
    return r * 2 * math.atan2(math.sqrt(h), math.sqrt(1 - h))


def route_points(course: dict) -> list[dict]:
    return [course["entry"]] + list(course.get("waypoints") or []) + [course["exit"]]


def max_route_shift_m(course: dict, prev: dict | None) -> float | None:
    """이전 코스 대비 지점 좌표가 가장 크게 움직인 거리(m). 이전 코스가 없거나 구조가 다르면 None."""
    if not prev:
        return None
    pa, pb = route_points(course), route_points(prev)
    if len(pa) != len(pb):
        return None
    shift = 0.0
    for x, y in zip(pa, pb):
        shift = max(shift, dist_km((float(x["lat"]), float(x["lon"])),
                                   (float(y["lat"]), float(y["lon"]))) * 1000)
    return shift


def number_km(v, allow_zero: bool = False) -> int | None:
    """숫자를 정수 km로 바꾼다 (bool 제외). allow_zero는 목적지형(destination) 코스만 True."""
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return None
    if not math.isfinite(v):
        return None
    if v < 0 or (v == 0 and not allow_zero):
        return None
    return int(round(v))


def _directions(course_id, pts: list[dict]) -> float | None:
    """카카오모빌리티 길찾기(이륜차 car_type=7) 1회 호출 → 주행 거리(m). 실패 시 None."""
    params = {
        "origin": f"{pts[0]['lon']},{pts[0]['lat']}",
        "destination": f"{pts[-1]['lon']},{pts[-1]['lat']}",
        "car_type": 7,
        "priority": "RECOMMEND",
        "summary": "true",
    }
    if len(pts) > 2:
        params["waypoints"] = "|".join(f"{p['lon']},{p['lat']}" for p in pts[1:-1])
    url = "https://apis-navi.kakaomobility.com/v1/directions?" + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"Authorization": f"KakaoAK {API_KEY}"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            data = json.load(r)
    except Exception as e:  # noqa: BLE001
        log(f"  ! 카카오모빌리티 길찾기 오류 ({course_id}): {e}")
        return None
    routes = data.get("routes") or []
    if not routes:
        log(f"  ! 카카오모빌리티 길찾기 응답에 경로 없음 ({course_id})")
        return None
    route = routes[0]
    if route.get("result_code") != 0:
        log(f"  ! 카카오모빌리티 길찾기 실패 ({course_id}, result_code {route.get('result_code')}: {route.get('result_msg')})")
        return None
    distance = (route.get("summary") or {}).get("distance")
    if not isinstance(distance, (int, float)) or isinstance(distance, bool) or distance <= 0:
        log(f"  ! 카카오모빌리티 길찾기 거리 값 없음 ({course_id})")
        return None
    return float(distance)


def direction_km(course: dict) -> int | None:
    """카카오모빌리티 길찾기(이륜차 car_type=7)로 실제 주행 거리(km)를 구한다.

    출발과 도착이 50m 안인 순환 코스는 마지막 경유지에서 끊어 두 번 호출해 합산한다.
    경유지도 없는 순환 코스는 계산을 생략하고 None을 돌려준다(리포트 courseKm만 사용).
    """
    pts = route_points(course)
    cid = course.get("id")
    wps = course.get("waypoints") or []
    if dist_km((pts[0]["lat"], pts[0]["lon"]), (pts[-1]["lat"], pts[-1]["lon"])) < CIRCULAR_KM:
        if not wps:
            return None
        first = [pts[0]] + list(wps)
        second = [wps[-1], pts[-1]]
        d1 = _directions(cid, first)
        if d1 is None:
            return None
        d2 = _directions(cid, second)
        if d2 is None:
            return None
        return int(round((d1 + d2) / 1000))
    distance = _directions(cid, pts)
    if distance is None:
        return None
    return int(round(distance / 1000))


def estimate_km(course: dict) -> int | None:
    """코스 지점(entry·waypoints·exit) 사이 Haversine 직선거리 합 × 1.35, 정수 km."""
    pts = route_points(course)
    if len(pts) < 2:
        return None
    total = sum(dist_km((float(pts[i]["lat"]), float(pts[i]["lon"])),
                        (float(pts[i + 1]["lat"]), float(pts[i + 1]["lon"])))
                for i in range(len(pts) - 1))
    if total <= 0:
        return None
    return int(round(total * ESTIMATE_FACTOR))


def apply_km(course: dict, raw: dict, prev: dict | None) -> None:
    """리포트 courseKm 또는 카카오모빌리티 계산값(COURSEKM_MODE=estimate면 직선거리 추정값)으로 courseKm를 채운다."""
    is_destination = (course.get("type") or "riding") == "destination"
    report_km = number_km(raw.get("courseKm"), allow_zero=is_destination)

    # 목적지형 코스는 출발=도착(0m)이어도 길찾기를 호출하지 않고 리포트 값만 쓴다.
    if is_destination:
        course["courseKm"] = report_km
        course["courseKmReport"] = report_km
        return

    # 경유지 없는 순환 코스는 길찾기 계산을 생략하고 리포트 값만 쓴다.
    pts = route_points(course)
    if (not (course.get("waypoints") or [])
            and dist_km((pts[0]["lat"], pts[0]["lon"]), (pts[-1]["lat"], pts[-1]["lon"])) < CIRCULAR_KM):
        course["courseKm"] = report_km
        course["courseKmReport"] = report_km
        return

    # COURSEKM_MODE=estimate: 길찾기(카카오모빌리티) 대신 직선거리 합 × 1.35로 계산한다.
    if COURSEKM_MODE == "estimate":
        calc_km = estimate_km(course)
        if calc_km is None:
            log(f"  ! '{course['title']}': 직선거리 추정값을 계산하지 못했습니다")
            course["courseKm"] = report_km
            course["courseKmCalc"] = None
            course["courseKmCalcStatus"] = "estimate_failed"
            course["courseKmReport"] = report_km
            return
        course["courseKm"] = report_km if report_km is not None else calc_km
        course["courseKmCalc"] = calc_km
        course["courseKmCalcStatus"] = "estimate"
        course["courseKmReport"] = report_km
        return

    # 좌표가 500m 이하로만 바뀐 코스는 길찾기를 다시 부르지 않고 기존 계산값을 유지한다.
    calc_km = None
    shift = max_route_shift_m(course, prev)
    if prev is not None and shift is not None and shift <= RECALC_THRESHOLD_M:
        calc_km = number_km(prev.get("courseKmCalc"))
        if calc_km is None and report_km is None:
            calc_km = number_km(prev.get("courseKm"))
    if calc_km is None:
        calc_km = direction_km(course)
        if calc_km is None:
            log(f"  ! '{course['title']}': 좌표가 500m 넘게 바뀌어 길찾기를 다시 계산했지만 실패")
            course["courseKm"] = report_km
            course["courseKmCalc"] = None
            course["courseKmCalcStatus"] = "recalc_failed"
            course["courseKmReport"] = report_km
            return
    course["courseKm"] = report_km if report_km is not None else calc_km
    course["courseKmCalc"] = calc_km
    course["courseKmReport"] = report_km


def norm_name(name) -> str:
    """가게 이름 비교용: 공백을 모두 지우고 소문자로."""
    return re.sub(r"\s+", "", name or "").casefold()


def check_course(course: dict) -> None:
    """최종 반영된 코스에 대해 겹침·직선거리·길이 경고를 로그에 남긴다."""
    title = course["title"]
    is_destination = (course.get("type") or "riding") == "destination"
    report_km = number_km(course.get("courseKmReport"), allow_zero=is_destination)
    calc_km = number_km(course.get("courseKmCalc"))

    pts = route_points(course)
    labels = ["출발"] + [f"경유{i + 1}" for i in range(len(course.get("waypoints") or []))] + ["도착"]
    places = ([("맛집", p) for p in course.get("fixedFoods") or []]
              + [("카페", p) for p in course.get("fixedCafes") or []]
              + [("숙소", p) for p in course.get("fixedLodgings") or []])

    # 지점 이름이 가게 이름과 같을 때만 겹침으로 본다 (300m 근접 기준은 오탐이 많아 제외).
    for label, pt in zip(labels, pts):
        pt_name = norm_name(pt.get("name"))
        if not pt_name:
            continue
        for kind, place in places:
            if pt_name == norm_name(place.get("name")):
                d = dist_km((pt["lat"], pt["lon"]), (place["lat"], place["lon"]))
                log(f"  ! 코스 지점이 가게와 겹침: '{title}' {label} '{pt.get('name')}' ↔ {kind} '{place.get('name')}' {d * 1000:.0f}m")

    spread = sum(dist_km((pts[i]["lat"], pts[i]["lon"]), (pts[i + 1]["lat"], pts[i + 1]["lon"]))
                 for i in range(len(pts) - 1))
    if (course.get("type") or "riding") == "riding" and spread < MIN_SPREAD_KM:
        log(f"  ! 코스 지점이 너무 가까움: '{title}' 직선거리 합 {spread:.1f}km")

    if report_km is not None and calc_km is not None and (report_km > calc_km * 2 or calc_km > report_km * 2):
        log(f"  ! 코스 길이 불일치 (리포트 {report_km} / 계산 {calc_km}): '{title}'")

    if calc_km is not None and calc_km > spread * 3:
        log(f"  ! 코스 길이 과다 (직선 {spread:.1f} / 계산 {calc_km}): '{title}'")


# ---------------- 리포트 읽기 ----------------

def extract_blocks(md: str) -> list[dict]:
    out = []
    for part in md.split(MARKER)[1:]:
        m = re.search(r"```json\s*(\{.*?\})\s*```", part, re.S)
        if not m:
            continue
        try:
            out.append(json.loads(m.group(1)))
        except json.JSONDecodeError as e:
            log(f"  ! JSON 형식 오류: {e}")
    return out


def normalize_badges(raw) -> list[dict]:
    """리포트 JSON 블록의 `badges`를 앱용 최소 필드로 정규화. 잘못된 항목은 버린다."""
    out = []
    for b in raw or []:
        if not isinstance(b, dict):
            continue
        typ = str(b.get("type") or "").strip()
        label = str(b.get("label") or "").strip()
        if typ not in BADGE_TYPES or not label:
            continue
        out.append({
            "type": typ,
            "label": label,
            "name": str(b.get("name") or "").strip() or None,
            "award": str(b.get("award") or "").strip() or None,
            "note": str(b.get("note") or "").strip() or None,
            "sourceUrl": str(b.get("sourceUrl") or "").strip() or None,
        })
    return out


def convert(c: dict, report_date: str, cache: dict, holds: set, prev: dict | None) -> dict | None:
    cid = (c.get("id") or "").strip()
    title = c.get("title")
    tier = c.get("tier")
    region = c.get("region") or ""
    if not cid or not title or tier not in TIERS or not c.get("start") or not c.get("end"):
        log(f"  - 건너뜀 '{title or cid}': 필수 항목(id/title/tier/start/end) 누락 또는 tier 값 오류")
        return None

    def prev_point(p: dict, kind: str, idx: int) -> dict | None:
        """OSM에서 못 찾거나 보류된 지점의 기존 좌표 (기존 data/courses.json)."""
        if not prev:
            return None
        name = p.get("name") or ""

        def ok(q: dict | None) -> bool:
            return (isinstance(q, dict) and q.get("name") == name
                    and isinstance(q.get("lat"), (int, float)) and isinstance(q.get("lon"), (int, float)))

        if kind == "entry":
            return prev.get("entry") if ok(prev.get("entry")) else None
        if kind == "exit":
            return prev.get("exit") if ok(prev.get("exit")) else None
        wps = prev.get("waypoints") or []
        if idx < len(wps) and ok(wps[idx]):
            return wps[idx]
        for q in wps:
            if ok(q):
                return q
        return None

    def point(p: dict, label: str, kind: str, idx: int) -> dict | None:
        name = p.get("name") or ""
        m_lat, m_lon = p.get("lat"), p.get("lon")
        if (isinstance(m_lat, (int, float)) and not isinstance(m_lat, bool)
                and isinstance(m_lon, (int, float)) and not isinstance(m_lon, bool)
                and -90 <= m_lat <= 90 and -180 <= m_lon <= 180):
            log(f"  · '{title}' {label} '{name}': 리포트 수동 좌표(OSM 확인) 사용 (coordSource osm-manual)")
            return {"name": name, "lat": float(m_lat), "lon": float(m_lon), "coordSource": "osm-manual"}
        if (cid, kind, name) in holds:
            fb = prev_point(p, kind, idx)
            if fb:
                log(f"  · '{title}' {label} '{name}': 보류 지점 — 기존 좌표 유지 (coordSource unmatched)")
                return {"name": name, "lat": float(fb["lat"]), "lon": float(fb["lon"]), "coordSource": "unmatched"}
            log(f"  ! '{title}' {label} '{name}': 보류 지점이지만 기존 좌표가 없음")
            return None
        src, lat, lon = osm_lookup(name, p.get("address"), cache)
        if src == "osm":
            return {"name": name, "lat": lat, "lon": lon, "coordSource": "osm"}
        fb = prev_point(p, kind, idx)
        if fb:
            log(f"  · '{title}' {label} '{name}': OSM 미탐색 — 기존 좌표 유지 (coordSource unmatched)")
            return {"name": name, "lat": float(fb["lat"]), "lon": float(fb["lon"]), "coordSource": "unmatched"}
        log(f"  ! '{title}' {label} '{name}' 좌표 못 찾음 (OSM Nominatim·리포트 좌표 없음)")
        return None

    start = point(c["start"], "출발", "entry", 0)
    end = point(c["end"], "도착", "exit", 0)
    if not start or not end:
        log(f"  - 건너뜀 '{title}': 출발 또는 도착 좌표 없음")
        return None
    origin = (start["lat"], start["lon"])

    def near(p: dict | None, label: str) -> dict | None:
        if p and dist_km(origin, (p["lat"], p["lon"])) > MAX_SPREAD_KM:
            log(f"  ! '{title}' {label} '{p['name']}'가 출발점에서 {MAX_SPREAD_KM}km 넘게 떨어져 제외 (잘못 찾았을 가능성)")
            return None
        return p

    if not near(end, "도착"):
        log(f"  - 건너뜀 '{title}': 도착 지점이 비정상적으로 멂")
        return None

    waypoints = []
    for i, w in enumerate((c.get("waypoints") or [])[:MAX_WAYPOINTS]):
        p = near(point(w, f"경유{i + 1}", "waypoint", i), f"경유{i + 1}")
        if p:
            waypoints.append(p)

    point_addrs = [p.get("address") for p in
                   [c.get("start")] + list(c.get("waypoints") or []) + [c.get("end")]
                   if isinstance(p, dict) and p.get("address")]

    def places(items: list, label: str) -> list[dict]:
        """리포트 JSON 블록의 장소 원문만 쓴다(카카오 로컬 검색 없음 · 카카오 ID·URL·좌표 없음).
        장소 주소의 시·군·구가 코스 지점과 같거나 인접할 때만 반영한다."""
        found = []
        for it in items or []:
            addr = (it.get("address") or "").strip()
            if not is_same_or_adjacent_region(addr, point_addrs):
                log(f"  ! '{title}' {label} '{it.get('name')}' 제외: 시·군·구가 코스 지점과 같거나 이웃이 아님 ({addr or '주소 없음'})")
                continue
            if not ROAD_ADDR_PATTERN.search(addr):
                log(f"  ! '{title}' {label} '{it.get('name')}' 도로명주소 형식 아님(참고 — 지번이거나 건물번호 없음): {addr or '주소 없음'}")
            p = {
                "name": (it.get("name") or "").strip(),
                "address": addr or None,
                "category": it.get("category"),
                "hours": it.get("hours"),
                "note": it.get("note"),
            }
            for k in EXTRA_PLACE_KEYS:
                if it.get(k) is not None and k not in p:
                    p[k] = it[k]
            found.append(p)
        return found

    foods = places(c.get("foods"), "맛집")
    cafes = places(c.get("cafes"), "카페")
    lodgings = places(c.get("lodgings"), "숙소")
    return {
        "id": cid,
        "title": title,
        "region": region,
        "tier": tier,
        "type": c.get("type") or "riding",
        "intro": c.get("intro") or "",
        "entry": start,
        "waypoints": waypoints,
        "exit": end,
        # foodZone·lodgingZone 중심은 카카오 장소 좌표 대신 코스 도착 지점(OSM 등) 좌표를 쓴다
        "foodZone": {"lat": end["lat"], "lon": end["lon"], "radiusM": 5000},
        "landmarkZone": {"lat": end["lat"], "lon": end["lon"], "radiusM": 10000},
        "lodgingZone": {"lat": end["lat"], "lon": end["lon"], "radiusM": 10000} if tier == "OVERNIGHT" else None,
        "fixedFoods": foods,
        "fixedCafes": cafes,
        "fixedLodgings": lodgings,
        "season": c.get("season"),
        "tags": [c.get("type") or "riding"],
        "badges": normalize_badges(c.get("badges")),
        "island": c.get("island"),
        "cautions": c.get("cautions") or [],
        "sourceUrl": c.get("sourceUrl"),
        "addedAt": report_date,
        "updatedAt": report_date,
    }


# ---------------- 메인 ----------------

def main() -> int:
    if not API_KEY and COURSEKM_MODE != "estimate":
        print("KAKAO_REST_API_KEY 가 없습니다 (길찾기 courseKm용 · 저장소 Settings > Secrets 확인)")
        return 1
    log(f"## courseKm 모드: {'estimate(코스 지점 직선거리 합 × 1.35)' if COURSEKM_MODE == 'estimate' else 'directions(카카오모빌리티 길찾기)'}")
    log("## 카카오 로컬 API 호출: 0회 (코드에서 제거 — 장소는 리포트 원문)")

    previous = {}
    if OUT.exists():
        try:
            previous = {c["id"]: c for c in json.loads(OUT.read_text(encoding="utf-8")).get("courses", [])}
        except Exception:  # noqa: BLE001
            previous = {}

    cache = load_osm_cache()
    holds = hold_keys(cache)
    log(f"## OSM 캐시: 질의 {len(cache.get('queries') or {})}개 · 보류 지점 {len(holds)}곳 · 이전 코스 {len(previous)}개")

    merged: dict[str, dict] = {}
    merged_raw: dict[str, dict] = {}
    for c in json.loads(BASE.read_text(encoding="utf-8")).get("courses", []):
        merged[c["id"]] = c

    # 리포트 블록을 먼저 모아 코스 id별로 최신 리포트(같은 날짜면 나중에 나온 파일)만 고른다.
    # 옛 리포트 버전은 어차피 유지되므로 변환(카카오 조회·OSM 조회)하지 않는다.
    winners: dict[str, tuple[str, str, dict, int]] = {}
    order = 0
    for f in sorted(REPORTS.glob("*.md")):
        for block in extract_blocks(f.read_text(encoding="utf-8")):
            date = str(block.get("reportDate") or f.stem[:10])
            for raw in block.get("courses") or []:
                cid = (raw.get("id") or "").strip()
                if not cid:
                    convert(raw, date, cache, holds, None)
                    continue
                old = winners.get(cid)
                if old and old[0] > date:
                    continue
                winners[cid] = (date, f.name, raw, order)
                order += 1

    for cid, (date, fname, raw, _) in sorted(winners.items(), key=lambda kv: kv[1][3]):
        title = raw.get("title") or cid
        course = convert(raw, date, cache, holds, previous.get(cid))
        if not course:
            continue
        old = merged.get(course["id"])
        if old and str(old.get("updatedAt", "")) > date:
            log(f"  = '{course['title']}': 더 최신 리포트 값이 있어 유지")
            continue
        merged[course["id"]] = course
        merged_raw[course["id"]] = raw
        log(f"  + '{course['title']}' 반영 ({fname} · 경유 {len(course['waypoints'])} · 맛집 {len(course['fixedFoods'])} · 카페 {len(course['fixedCafes'])})")

    # 처음 들어온 날짜는 유지
    for cid, c in merged.items():
        if cid in previous and previous[cid].get("addedAt"):
            c["addedAt"] = min(str(previous[cid]["addedAt"]), str(c.get("addedAt") or "9999"))

    # 최종 반영된 코스만 길이를 채우고 검사해 경고를 남긴다.
    log("## 코스 길이·검사")
    for cid, c in merged.items():
        apply_km(c, merged_raw.get(cid, {}), previous.get(cid))
        log(f"  · '{c['title']}': courseKm {c.get('courseKm')}")
        check_course(c)
        c.pop("courseKmReport", None)

    courses = sorted(merged.values(), key=lambda c: (str(c.get("addedAt") or ""), c["id"]), reverse=True)
    version = max((str(c.get("updatedAt") or "") for c in courses), default="")
    new_doc = {"attribution": ATTRIBUTION, "version": version, "courses": courses}

    old_doc = None
    if OUT.exists():
        try:
            old_doc = json.loads(OUT.read_text(encoding="utf-8"))
            old_doc.pop("generatedAt", None)
        except Exception:  # noqa: BLE001
            old_doc = None

    if old_doc == new_doc:
        log("변경 없음")
    else:
        new_doc_out = {"attribution": ATTRIBUTION, "version": version,
                       "generatedAt": datetime.now(KST).isoformat(timespec="seconds"), "courses": courses}
        OUT.write_text(json.dumps(new_doc_out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        log(f"courses.json 갱신: 코스 {len(courses)}개, version {version}")

    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as s:
            s.write("### MotoGacha 코스 빌드\n\n```\n" + "\n".join(logs) + "\n```\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
