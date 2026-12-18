"""
reports/*.md 의 앱용 JSON 블록 + data/base-courses.json 을 합쳐 data/courses.json 생성.

- 좌표는 카카오 로컬 API(주소 검색 → 키워드 검색 순)로 채움. 키는 환경변수 KAKAO_REST_API_KEY.
- 출발·도착 좌표를 못 찾은 코스는 넣지 않고 로그에 남김.
- 같은 id면 최신 리포트가 우선. addedAt(처음 들어온 날)은 기존 courses.json 값을 유지.
- 표준 라이브러리만 사용.
"""
import json
import math
import os
import re
import sys
import urllib.parse
import urllib.request
from datetime import datetime, timezone, timedelta
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPORTS = ROOT / "reports"
BASE = ROOT / "data" / "base-courses.json"
OUT = ROOT / "data" / "courses.json"

MARKER = "<!-- motogacha-courses -->"
TIERS = {"ONE_HOUR", "THREE_HOURS", "OVERNIGHT"}
MAX_WAYPOINTS = 2          # 카카오내비 경유지 3개 중 1개는 맛집 자리
MAX_SPREAD_KM = 150        # 한 코스 안의 지점이 출발점에서 이보다 멀면 잘못 찾은 것으로 봄
MIN_SPREAD_KM = 10         # 라이딩 코스의 지점 사이 직선거리 합이 이보다 짧으면 경고
CIRCULAR_KM = 0.05        # 출발과 도착이 이보다 가까우면 순환 코스로 봄 (50m)
KST = timezone(timedelta(hours=9))

API_KEY = os.environ.get("KAKAO_REST_API_KEY", "").strip()
logs: list[str] = []


def log(msg: str) -> None:
    print(msg)
    logs.append(msg)


# ---------------- 카카오 로컬 API ----------------

def kakao(path: str, query: str) -> list[dict]:
    url = f"https://dapi.kakao.com{path}?" + urllib.parse.urlencode({"query": query, "size": 15})
    req = urllib.request.Request(url, headers={"Authorization": f"KakaoAK {API_KEY}"})
    try:
        with urllib.request.urlopen(req, timeout=10) as r:
            return json.load(r).get("documents", [])
    except Exception as e:  # noqa: BLE001
        log(f"  ! 카카오 API 오류 ({path}, '{query}'): {e}")
        return []


def geocode(name: str, address: str | None, region: str) -> tuple[float, float] | None:
    """주소 → 주소로 키워드 → '장소명 지역' 키워드 순으로 시도"""
    if address:
        docs = kakao("/v2/local/search/address.json", address)
        if docs:
            return float(docs[0]["y"]), float(docs[0]["x"])
        docs = kakao("/v2/local/search/keyword.json", address)
        if docs:
            return float(docs[0]["y"]), float(docs[0]["x"])
    docs = kakao("/v2/local/search/keyword.json", f"{region} {name}".strip())
    if docs:
        return float(docs[0]["y"]), float(docs[0]["x"])
    return None


def find_place(spot: dict, region: str) -> dict | None:
    """맛집·숙소: kakaoPlaceId가 있으면 그 ID와 일치하는 결과만 사용"""
    name = spot.get("name") or ""
    address = spot.get("address")
    pid = str(spot.get("kakaoPlaceId") or "").strip()
    queries = [f"{region} {name}".strip(), name]
    if address:
        queries.insert(0, f"{name} {address}")

    for q in queries:
        docs = kakao("/v2/local/search/keyword.json", q)
        if pid:
            hit = next((d for d in docs if str(d.get("id")) == pid), None)
        else:
            hit = next((d for d in docs if name.replace(" ", "") in d.get("place_name", "").replace(" ", "")), None)
        if hit:
            return {
                "name": hit["place_name"],
                "lat": float(hit["y"]),
                "lon": float(hit["x"]),
                "category": spot.get("category") or hit.get("category_name", "").split(">")[-1].strip(),
                "hours": spot.get("hours"),
                "note": spot.get("note"),
                "url": f"http://place.map.kakao.com/{hit['id']}",
            }

    # ID가 없을 때만 주소 좌표로 대체 (ID가 있는데 못 찾으면 잘못된 가게일 수 있어 제외)
    if not pid and address:
        pt = geocode(name, address, region)
        if pt:
            return {"name": name, "lat": pt[0], "lon": pt[1], "category": spot.get("category"),
                    "hours": spot.get("hours"), "note": spot.get("note"), "url": None}
    return None


def dist_km(a: tuple[float, float], b: tuple[float, float]) -> float:
    r = 6371.0
    dlat = math.radians(b[0] - a[0])
    dlon = math.radians(b[1] - a[1])
    h = math.sin(dlat / 2) ** 2 + math.cos(math.radians(a[0])) * math.cos(math.radians(b[0])) * math.sin(dlon / 2) ** 2
    return r * 2 * math.atan2(math.sqrt(h), math.sqrt(1 - h))


def route_points(course: dict) -> list[dict]:
    return [course["entry"]] + list(course.get("waypoints") or []) + [course["exit"]]


def same_route(a: dict, b: dict) -> bool:
    """entry·waypoints·exit 좌표가 모두 같으면 같은 경로로 본다."""
    pa, pb = route_points(a), route_points(b)
    if len(pa) != len(pb):
        return False
    for x, y in zip(pa, pb):
        if abs(float(x["lat"]) - float(y["lat"])) > 1e-5 or abs(float(x["lon"]) - float(y["lon"])) > 1e-5:
            return False
    return True


def number_km(v) -> int | None:
    """0보다 큰 숫자만 정수 km로 바꾼다 (bool 제외)."""
    if isinstance(v, bool) or not isinstance(v, (int, float)):
        return None
    if not math.isfinite(v) or v <= 0:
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


def apply_km(course: dict, raw: dict, prev: dict | None) -> None:
    """리포트 courseKm 또는 카카오모빌리티 계산값으로 courseKm를 채운다."""
    report_km = number_km(raw.get("courseKm"))

    # 경유지 없는 순환 코스는 길찾기 계산을 생략하고 리포트 값만 쓴다.
    pts = route_points(course)
    if (not (course.get("waypoints") or [])
            and dist_km((pts[0]["lat"], pts[0]["lon"]), (pts[-1]["lat"], pts[-1]["lon"])) < CIRCULAR_KM):
        course["courseKm"] = report_km
        course["courseKmReport"] = report_km
        return

    # 같은 id·같은 좌표로 이전에 계산해 둔 값이 있으면 API를 다시 부르지 않는다.
    calc_km = None
    if prev and same_route(course, prev):
        calc_km = number_km(prev.get("courseKmCalc"))
        if calc_km is None and report_km is None:
            calc_km = number_km(prev.get("courseKm"))
    if calc_km is None:
        calc_km = direction_km(course)

    course["courseKm"] = report_km if report_km is not None else calc_km
    if calc_km is not None:
        course["courseKmCalc"] = calc_km
    course["courseKmReport"] = report_km


def norm_name(name) -> str:
    """가게 이름 비교용: 공백을 모두 지우고 소문자로."""
    return re.sub(r"\s+", "", name or "").casefold()


def check_course(course: dict) -> None:
    """최종 반영된 코스에 대해 겹침·직선거리·길이 경고를 로그에 남긴다."""
    title = course["title"]
    report_km = number_km(course.get("courseKmReport"))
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


def convert(c: dict, report_date: str) -> dict | None:
    cid = (c.get("id") or "").strip()
    title = c.get("title")
    tier = c.get("tier")
    region = c.get("region") or ""
    if not cid or not title or tier not in TIERS or not c.get("start") or not c.get("end"):
        log(f"  - 건너뜀 '{title or cid}': 필수 항목(id/title/tier/start/end) 누락 또는 tier 값 오류")
        return None

    def point(p: dict, label: str) -> dict | None:
        pt = geocode(p.get("name") or "", p.get("address"), region)
        if not pt:
            log(f"  ! '{title}' {label} '{p.get('name')}' 좌표 못 찾음")
            return None
        return {"name": p.get("name") or label, "lat": pt[0], "lon": pt[1]}

    start = point(c["start"], "출발")
    end = point(c["end"], "도착")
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
        p = near(point(w, f"경유{i + 1}"), f"경유{i + 1}")
        if p:
            waypoints.append(p)

    def places(items: list, label: str) -> list[dict]:
        found = []
        for it in items or []:
            p = near(find_place(it, region), label)
            if p:
                found.append(p)
            else:
                log(f"  ! '{title}' {label} '{it.get('name')}' 확인 못 해 제외")
        return found

    foods = places(c.get("foods"), "맛집")
    cafes = places(c.get("cafes"), "카페")
    lodgings = places(c.get("lodgings"), "숙소")

    food_center = foods[0] if foods else end
    lodge_center = lodgings[0] if lodgings else end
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
        "foodZone": {"lat": food_center["lat"], "lon": food_center["lon"], "radiusM": 5000},
        "landmarkZone": {"lat": end["lat"], "lon": end["lon"], "radiusM": 10000},
        "lodgingZone": {"lat": lodge_center["lat"], "lon": lodge_center["lon"], "radiusM": 10000} if tier == "OVERNIGHT" else None,
        "fixedFoods": foods,
        "fixedCafes": cafes,
        "fixedLodgings": lodgings,
        "season": c.get("season"),
        "tags": [c.get("type") or "riding"],
        "island": c.get("island"),
        "cautions": c.get("cautions") or [],
        "sourceUrl": c.get("sourceUrl"),
        "addedAt": report_date,
        "updatedAt": report_date,
    }


# ---------------- 메인 ----------------

def main() -> int:
    if not API_KEY:
        print("KAKAO_REST_API_KEY 가 없습니다 (저장소 Settings > Secrets 확인)")
        return 1

    previous = {}
    if OUT.exists():
        try:
            previous = {c["id"]: c for c in json.loads(OUT.read_text(encoding="utf-8")).get("courses", [])}
        except Exception:  # noqa: BLE001
            previous = {}

    merged: dict[str, dict] = {}
    merged_raw: dict[str, dict] = {}
    for c in json.loads(BASE.read_text(encoding="utf-8")).get("courses", []):
        merged[c["id"]] = c

    report_files = sorted(REPORTS.glob("*.md"))
    for f in report_files:
        log(f"## {f.name}")
        for block in extract_blocks(f.read_text(encoding="utf-8")):
            date = block.get("reportDate") or f.stem[:10]
            for raw in block.get("courses") or []:
                course = convert(raw, date)
                if not course:
                    continue
                old = merged.get(course["id"])
                if old and str(old.get("updatedAt", "")) > date:
                    log(f"  = '{course['title']}': 더 최신 리포트 값이 있어 유지")
                    continue
                merged[course["id"]] = course
                merged_raw[course["id"]] = raw
                log(f"  + '{course['title']}' 반영 (경유 {len(course['waypoints'])} · 맛집 {len(course['fixedFoods'])} · 카페 {len(course['fixedCafes'])})")

    # 처음 들어온 날짜는 유지
    for cid, c in merged.items():
        if cid in previous and previous[cid].get("addedAt"):
            c["addedAt"] = min(str(previous[cid]["addedAt"]), str(c.get("addedAt") or "9999"))

    # 최종 반영된 코스만 길이를 채우고 검사해 경고를 남긴다 (예전 리포트 버전은 건너뜀).
    log("## 코스 길이·검사")
    for cid, c in merged.items():
        apply_km(c, merged_raw.get(cid, {}), previous.get(cid))
        log(f"  · '{c['title']}': courseKm {c.get('courseKm')}")
        check_course(c)
        c.pop("courseKmReport", None)

    courses = sorted(merged.values(), key=lambda c: (str(c.get("addedAt") or ""), c["id"]), reverse=True)
    version = max((str(c.get("updatedAt") or "") for c in courses), default="")
    new_doc = {"version": version, "courses": courses}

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
        new_doc_out = {"version": version, "generatedAt": datetime.now(KST).isoformat(timespec="seconds"), "courses": courses}
        OUT.write_text(json.dumps(new_doc_out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        log(f"courses.json 갱신: 코스 {len(courses)}개, version {version}")

    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as s:
            s.write("### MotoGacha 코스 빌드\n\n```\n" + "\n".join(logs) + "\n```\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
