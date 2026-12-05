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
        "courseKm": None,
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
                log(f"  + '{course['title']}' 반영 (경유 {len(course['waypoints'])} · 맛집 {len(course['fixedFoods'])} · 카페 {len(course['fixedCafes'])})")

    # 처음 들어온 날짜는 유지
    for cid, c in merged.items():
        if cid in previous and previous[cid].get("addedAt"):
            c["addedAt"] = min(str(previous[cid]["addedAt"]), str(c.get("addedAt") or "9999"))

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
