"""
data/courses.json 의 모든 코스(entry·exit 좌표)에 대해 기상청 단기예보(getVilageFcst)를 받아
오늘~3일 뒤 날씨 요약을 data/weather.json 으로 생성한다.

- 좌표 → 기상청 격자(nx, ny) LCC(DFS) 변환, 격자당 1번만 호출(0.2초 간격, 실패 시 최대 3회 시도).
- 코스의 두 격자(entry/exit)는 '더 나쁜 쪽' 기준으로 합친다.
- 예보가 없는 날은 빼고, 날씨를 하나도 못 받은 코스는 뺀다.
- 전체 실패(키 오류·모든 격자 실패 등)면 기존 data/weather.json 을 그대로 두고 종료코드 1.
- generatedAt 을 뺀 내용이 이전과 같으면 파일을 덮어쓰지 않고 종료.
- 키는 환경변수 KMA_SERVICE_KEY(공공데이터포털 Decoding 키). 로그/예외에 키나 키가 든 URL 을 남기지 않는다.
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
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COURSES = ROOT / "data" / "courses.json"
OUT = ROOT / "data" / "weather.json"

KST = timezone(timedelta(hours=9))
API_URL = "http://apis.data.go.kr/1360000/VilageFcstInfoService_2.0/getVilageFcst"
ISSUE_HOURS = (2, 5, 8, 11, 14, 17, 20, 23)  # 매 3시간 발표
FORECAST_DAYS = 4  # 오늘 포함 4일(오늘~+3일)
SLEEP_BETWEEN = 0.2
MAX_TRIES = 3  # 실패 시 재시도 포함 최대 시도 횟수
TIMEOUT = 20
OUTAGE_GRIDS = 5  # 처음부터 연달아 이만큼 격자가 실패하면 기상청 장애로 보고 바로 중단
SOURCE = "기상청 단기예보"

# 인증 키 자체 오류 — 재시도·이전 발표 시각 시도 없이 바로 중단
AUTH_ERROR_CODES = {"20", "21", "30", "31", "32", "33"}
AUTH_ERROR_MARKERS = (
    "SERVICE_KEY",
    "ACCESS_DENIED",
    "DEADLINE",
    "UNREGISTERED_IP",
    "UNSIGNED_CALL",
)

SKY_LABEL = {"1": "맑음", "2": "구름많음", "3": "구름많음", "4": "흐림"}
SKY_RANK = {"맑음": 0, "구름많음": 1, "흐림": 2}
PTY_LABEL = {
    "1": "비",
    "2": "비/눈",
    "3": "눈",
    "4": "소나기",
    "5": "빗방울",
    "6": "빗방울눈날림",
    "7": "눈날림",
}
PTY_RANK = {
    "소나기": 1,
    "빗방울": 1,
    "비": 2,
    "빗방울눈날림": 2,
    "눈날림": 2,
    "비/눈": 3,
    "눈": 3,
}

SERVICE_KEY = os.environ.get("KMA_SERVICE_KEY", "").strip()

# 실행 중 채워지는 카운터
call_count = 0
_last_call_at = 0.0


class AuthError(Exception):
    """인증 키 자체 오류(resultCode/resultMsg)."""

    def __init__(self, code: str, msg: str):
        super().__init__(f"resultCode={code}, resultMsg={msg}")
        self.code = code
        self.msg = msg


class OutageError(Exception):
    """기상청 서버 장애로 보이는 경우(처음 격자들이 연달아 실패)."""


class FetchError(Exception):
    """일시적 호출 실패(네트워크, HTTP 5xx 등)."""


def log(msg: str) -> None:
    print(msg, flush=True)


def mask(text: object) -> str:
    """로그에 키가 새지 않도록 마스킹."""
    s = str(text)
    if SERVICE_KEY:
        s = s.replace(SERVICE_KEY, "***")
        s = s.replace(urllib.parse.quote(SERVICE_KEY, safe=""), "***")
    s = re.sub(r"(serviceKey=)[^&\s'\"<>]+", r"\1***", s)
    return s


# ---------------- 좌표 → 격자 (기상청 LCC DFS) ----------------

def latlon_to_grid(lat: float, lon: float) -> tuple[int, int]:
    """기상청 단기예보 격자 좌표(nx, ny). 서울시청 (37.5665, 126.9780) → (60, 127)."""
    RE = 6371.00877
    GRID = 5.0
    SLAT1 = 30.0
    SLAT2 = 60.0
    OLON = 126.0
    OLAT = 38.0
    XO = 43
    YO = 136
    DEGRAD = math.pi / 180.0

    re_grid = RE / GRID
    slat1 = SLAT1 * DEGRAD
    slat2 = SLAT2 * DEGRAD
    olon = OLON * DEGRAD
    olat = OLAT * DEGRAD

    sn = math.tan(math.pi * 0.25 + slat2 * 0.5) / math.tan(math.pi * 0.25 + slat1 * 0.5)
    sn = math.log(math.cos(slat1) / math.cos(slat2)) / math.log(sn)
    sf = math.tan(math.pi * 0.25 + slat1 * 0.5)
    sf = math.pow(sf, sn) * math.cos(slat1) / sn
    ro = math.tan(math.pi * 0.25 + olat * 0.5)
    ro = re_grid * sf / math.pow(ro, sn)

    ra = math.tan(math.pi * 0.25 + lat * DEGRAD * 0.5)
    ra = re_grid * sf / math.pow(ra, sn)
    theta = lon * DEGRAD - olon
    if theta > math.pi:
        theta -= 2.0 * math.pi
    if theta < -math.pi:
        theta += 2.0 * math.pi
    theta *= sn

    x = math.floor(ra * math.sin(theta) + XO + 0.5)
    y = math.floor(ro - ra * math.cos(theta) + YO + 0.5)
    return int(x), int(y)


# ---------------- 발표 시각 ----------------

def base_times(now: datetime) -> tuple[datetime, datetime]:
    """
    (가장 최근 발표 시각, 그 이전 발표 시각) — KST.
    '지금보다 10분 이상 지난' 발표 시각 중 가장 최근 것.
    예: 00:05 → 전날 2300, 02:10 → 당일 0200.
    """
    now = now.astimezone(KST)
    cutoff = now - timedelta(minutes=10)
    candidates = []
    for shift in (0, -1, -2):
        d = (cutoff + timedelta(days=shift)).date()
        for h in ISSUE_HOURS:
            candidates.append(datetime(d.year, d.month, d.day, h, 0, tzinfo=KST))
    eligible = [c for c in candidates if c <= cutoff]
    latest = max(eligible)
    return latest, latest - timedelta(hours=3)


# ---------------- API 호출 ----------------

def _parse_response(raw: str) -> tuple[str, str, list[dict]]:
    """(resultCode, resultMsg, items). JSON·XML 오류 응답 모두 처리."""
    try:
        data = json.loads(raw)
    except Exception:  # noqa: BLE001
        data = None
    if isinstance(data, dict) and "response" in data:
        resp = data.get("response") or {}
        header = resp.get("header") or {}
        code = str(header.get("resultCode", "")).strip()
        msg = str(header.get("resultMsg", "")).strip()
        body = resp.get("body") or {}
        items = (body.get("items") or {}).get("item") or []
        if isinstance(items, dict):
            items = [items]
        if not isinstance(items, list):
            items = []
        return code, msg, items

    code = ""
    msg = ""
    m = re.search(r"<returnReasonCode>\s*([^<]+?)\s*</returnReasonCode>", raw)
    if m:
        code = m.group(1).strip()
    m = re.search(r"<returnAuthMsg>\s*([^<]+?)\s*</returnAuthMsg>", raw)
    if m:
        msg = m.group(1).strip()
    if not msg:
        m = re.search(r"<resultMsg>\s*([^<]+?)\s*</resultMsg>", raw)
        if m:
            msg = m.group(1).strip()
    if not code:
        m = re.search(r"<resultCode>\s*([^<]+?)\s*</resultCode>", raw)
        if m:
            code = m.group(1).strip()
    return code, msg, []


def _is_auth_error(code: str, msg: str) -> bool:
    if code in AUTH_ERROR_CODES:
        return True
    up = (msg or "").upper()
    return any(marker in up for marker in AUTH_ERROR_MARKERS)


def _call_api(nx: int, ny: int, base: datetime) -> tuple[str, str, list[dict]]:
    global call_count, _last_call_at
    if call_count > 0:
        wait = SLEEP_BETWEEN - (time.monotonic() - _last_call_at)
        if wait > 0:
            time.sleep(wait)
    params = {
        "serviceKey": SERVICE_KEY,
        "dataType": "JSON",
        "pageNo": "1",
        "numOfRows": "1500",
        "base_date": base.strftime("%Y%m%d"),
        "base_time": base.strftime("%H%M"),
        "nx": str(nx),
        "ny": str(ny),
    }
    url = API_URL + "?" + urllib.parse.urlencode(params, safe="")
    req = urllib.request.Request(url, headers={"Accept": "application/json"})
    call_count += 1
    _last_call_at = time.monotonic()
    try:
        with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
            raw = r.read().decode("utf-8", errors="replace")
    except urllib.error.HTTPError as e:
        body = ""
        try:
            body = e.read().decode("utf-8", errors="replace")
        except Exception:  # noqa: BLE001
            pass
        code, msg, _ = _parse_response(body)
        if _is_auth_error(code, msg) or e.code in (401, 403):
            if _is_auth_error(code, msg) or not code:
                raise AuthError(code or str(e.code), msg or f"HTTP {e.code}")
        raise FetchError(f"HTTP {e.code} (resultCode={code}, resultMsg={msg})")
    except Exception as e:  # noqa: BLE001
        # URL 이 들어갈 수 있는 예외 메시지는 마스킹해서 남긴다
        raise FetchError(f"{type(e).__name__}: {mask(e)}")
    code, msg, items = _parse_response(raw)
    return code, msg, items


def fetch_grid(nx: int, ny: int, bases: tuple[datetime, datetime]) -> tuple[list[dict] | None, datetime | None]:
    """
    한 격자의 예보를 받는다. 최신 발표 시각 → (데이터 없음/오류) 이전 발표 시각 한 번 더.
    일시 오류는 최대 3회 시도. 인증 키 오류면 AuthError 를 그대로 올린다.
    """
    latest, prev = bases
    for base in (latest, prev):
        transient = 0
        while transient < MAX_TRIES:
            try:
                code, msg, items = _call_api(nx, ny, base)
            except AuthError:
                raise
            except FetchError as e:
                transient += 1
                log(f"  ! 격자 ({nx},{ny}) {base:%Y%m%d %H%M} 호출 실패 {transient}/{MAX_TRIES}: {mask(e)}")
                continue
            if code == "00" and items:
                return items, base
            if _is_auth_error(code, msg):
                raise AuthError(code, msg)
            # NO_DATA(03)·빈 결과 등 → 이전 발표 시각으로 한 번 더
            log(
                f"  · 격자 ({nx},{ny}) {base:%Y%m%d %H%M} 예보 없음/오류 "
                f"(resultCode={code}, resultMsg={msg}) — 이전 발표 시각으로 재시도"
            )
            break
        else:
            # 일시 오류 3회 시도 모두 실패
            return None, None
    return None, None


# ---------------- 날씨 요약 ----------------

def _num(v: object) -> float | None:
    try:
        return float(str(v).strip())
    except (TypeError, ValueError):
        return None


def _hour(item: dict) -> int:
    t = str(item.get("fcstTime", "")).strip()
    try:
        return int(t) // 100
    except ValueError:
        return -1


def _has_snow(v: object) -> bool:
    """SNO 값에 실제 적설이 있는지. '적설없음', 0, 0.0cm 등은 아님."""
    s = str(v or "").strip()
    if not s or "적설없음" in s:
        return False
    m = re.search(r"-?\d+(?:\.\d+)?", s.replace(",", ""))
    if m:
        try:
            return float(m.group(0)) > 0
        except ValueError:
            return False
    return False


def _window_summary(day: list[dict], lo: int, hi: int) -> dict:
    """lo~hi시(포함) 구간의 하늘·강수·강수확률."""
    sub = [it for it in day if lo <= _hour(it) <= hi]
    skies = []
    pties = []
    pops = []
    for it in sub:
        cat = it.get("category")
        val = str(it.get("fcstValue", "")).strip()
        if cat == "SKY":
            label = SKY_LABEL.get(val)
            if label:
                skies.append(label)
        elif cat == "PTY":
            label = PTY_LABEL.get(val)
            if label:
                pties.append(label)
        elif cat == "POP":
            n = _num(val)
            if n is not None:
                pops.append(n)
    sky = max(skies, key=lambda s: SKY_RANK.get(s, 0)) if skies else None
    rain = max(pties, key=lambda p: PTY_RANK.get(p, 0)) if pties else None
    pop = int(round(max(pops))) if pops else 0
    return {"sky": sky, "rain": rain, "pop": pop}


def summarize_grid_day(items: list[dict], date_str: str) -> dict | None:
    """한 격자의 하루(YYYY-MM-DD) 요약. 예보가 없으면 None."""
    day = [it for it in items if str(it.get("fcstDate", "")).strip() == date_str.replace("-", "")]
    if not day:
        return None

    def values(cat: str) -> list[float]:
        out = []
        for it in day:
            if it.get("category") == cat:
                n = _num(it.get("fcstValue"))
                if n is not None:
                    out.append(n)
        return out

    tmp = values("TMP")
    tmn = values("TMN")
    tmx = values("TMX")
    if tmn:
        tmin = int(round(tmn[0]))
    elif tmp:
        tmin = int(round(min(tmp)))
    else:
        tmin = None
    if tmx:
        tmax = int(round(tmx[0]))
    elif tmp:
        tmax = int(round(max(tmp)))
    else:
        tmax = None

    am = _window_summary(day, 6, 11)   # 06~11시
    pm = _window_summary(day, 12, 17)  # 12~17시

    daytime = [it for it in day if 6 <= _hour(it) <= 18]  # 06~18시
    pops = [_num(it.get("fcstValue")) for it in daytime if it.get("category") == "POP"]
    pops = [p for p in pops if p is not None]
    winds = [_num(it.get("fcstValue")) for it in daytime if it.get("category") == "WSD"]
    winds = [w for w in winds if w is not None]
    pop_max = int(round(max(pops))) if pops else 0
    wind_max = round(max(winds), 1) if winds else 0.0

    snow = any(_has_snow(it.get("fcstValue")) for it in day if it.get("category") == "SNO")
    if not snow:
        snow = any(
            str(it.get("fcstValue", "")).strip() in ("2", "3")
            for it in day
            if it.get("category") == "PTY"
        )

    flags = []
    if pop_max >= 60:
        flags.append("rain")
    if wind_max >= 9:
        flags.append("wind")
    if tmin is not None and tmin <= 0:
        flags.append("ice")
    if snow:
        flags.append("snow")

    return {
        "date": date_str,
        "tmin": tmin,
        "tmax": tmax,
        "am": am,
        "pm": pm,
        "popMax": pop_max,
        "windMax": wind_max,
        "flags": flags,
    }


def _worst_sky(labels: list[str | None]) -> str | None:
    vals = [s for s in labels if s]
    return max(vals, key=lambda s: SKY_RANK.get(s, 0)) if vals else None


def _worst_rain(labels: list[str | None]) -> str | None:
    vals = [p for p in labels if p]
    return max(vals, key=lambda p: PTY_RANK.get(p, 0)) if vals else None


def merge_day_summaries(days: list[dict]) -> dict:
    """여러 격자의 같은 날 요약을 '더 나쁜 쪽' 기준으로 합친다."""
    tmins = [d["tmin"] for d in days if d.get("tmin") is not None]
    tmaxs = [d["tmax"] for d in days if d.get("tmax") is not None]
    tmin = min(tmins) if tmins else None
    tmax = max(tmaxs) if tmaxs else None
    pop_max = max(int(d.get("popMax") or 0) for d in days)
    wind_max = round(max(float(d.get("windMax") or 0.0) for d in days), 1)
    out = {
        "date": days[0]["date"],
        "tmin": tmin,
        "tmax": tmax,
        "am": {
            "sky": _worst_sky([d["am"].get("sky") for d in days]),
            "rain": _worst_rain([d["am"].get("rain") for d in days]),
            "pop": max(int(d["am"].get("pop") or 0) for d in days),
        },
        "pm": {
            "sky": _worst_sky([d["pm"].get("sky") for d in days]),
            "rain": _worst_rain([d["pm"].get("rain") for d in days]),
            "pop": max(int(d["pm"].get("pop") or 0) for d in days),
        },
        "popMax": pop_max,
        "windMax": wind_max,
    }
    snow = any("snow" in d.get("flags", []) for d in days)
    flags = []
    if pop_max >= 60:
        flags.append("rain")
    if wind_max >= 9:
        flags.append("wind")
    if tmin is not None and tmin <= 0:
        flags.append("ice")
    if snow:
        flags.append("snow")
    out["flags"] = flags
    return out


# ---------------- 메인 ----------------

def course_grids(course: dict) -> list[tuple[int, int]]:
    grids: list[tuple[int, int]] = []
    for key in ("entry", "exit"):
        p = course.get(key) or {}
        if p.get("lat") is None or p.get("lon") is None:
            continue
        g = latlon_to_grid(float(p["lat"]), float(p["lon"]))
        if g not in grids:
            grids.append(g)
    return grids


def build(now: datetime) -> tuple[dict, dict]:
    """weather.json 내용과 카운터 반환."""
    with open(COURSES, encoding="utf-8") as f:
        courses_data = json.load(f)
    courses = courses_data.get("courses") or []

    # 코스별 격자 + 전체 고유 격자
    per_course: list[tuple[str, list[tuple[int, int]]]] = []
    all_grids: list[tuple[int, int]] = []
    for c in courses:
        cid = c.get("id")
        if not cid:
            continue
        grids = course_grids(c)
        per_course.append((cid, grids))
        for g in grids:
            if g not in all_grids:
                all_grids.append(g)

    bases = base_times(now)
    log(f"기준 시각(KST): {now.astimezone(KST).isoformat(timespec='seconds')}")
    log(f"발표 시각: 최신 {bases[0]:%Y%m%d %H%M} / 이전 {bases[1]:%Y%m%d %H%M}")
    log(f"코스 {len(per_course)}개, 격자 {len(all_grids)}개")

    grid_items: dict[tuple[int, int], list[dict]] = {}
    grid_base: dict[tuple[int, int], datetime] = {}
    failed_grids: list[tuple[int, int]] = []

    for g in all_grids:
        try:
            items, used = fetch_grid(g[0], g[1], bases)
        except AuthError:
            raise
        if items is None or used is None:
            failed_grids.append(g)
            if not grid_items and len(failed_grids) >= OUTAGE_GRIDS:
                raise OutageError(f"처음 격자 {len(failed_grids)}곳 연속 실패")
            continue
        grid_items[g] = items
        grid_base[g] = used
        log(
            f"  · 격자 ({g[0]},{g[1]}) {used:%Y%m%d %H%M}: 항목 {len(items)}개"
        )

    today = now.astimezone(KST).date()
    dates = [(today + timedelta(days=i)).isoformat() for i in range(FORECAST_DAYS)]

    out_courses: dict[str, list[dict]] = {}
    for cid, grids in per_course:
        ok_grids = [g for g in grids if g in grid_items]
        if not ok_grids:
            continue
        days_out: list[dict] = []
        for date_str in dates:
            day_parts = []
            for g in ok_grids:
                s = summarize_grid_day(grid_items[g], date_str)
                if s is not None:
                    day_parts.append(s)
            if day_parts:
                days_out.append(merge_day_summaries(day_parts))
        if days_out:
            out_courses[cid] = days_out

    used_bases = [grid_base[g] for g in grid_items]
    base = max(used_bases) if used_bases else bases[0]
    payload = {
        "generatedAt": now.astimezone(KST).isoformat(timespec="seconds"),
        "base": f"{base:%Y%m%d %H%M}",
        "source": SOURCE,
        "courses": out_courses,
    }
    stats = {
        "grids": len(all_grids),
        "calls": call_count,
        "failed_grids": len(failed_grids),
        "failed_calls": call_count - len(grid_items),  # 참고용
    }
    return payload, stats


def main() -> int:
    if not SERVICE_KEY:
        log("오류: 환경변수 KMA_SERVICE_KEY 가 비어 있습니다.")
        return 1

    now = datetime.now(KST)
    try:
        payload, stats = build(now)
    except AuthError as e:
        log(f"인증 키 오류로 중단: resultCode={e.code}, resultMsg={e.msg}")
        return 1
    except OutageError as e:
        log(f"기상청 응답 없음으로 중단({e}). 기존 data/weather.json 을 유지합니다.")
        return 1
    except Exception as e:  # noqa: BLE001
        log(f"오류: {type(e).__name__}: {mask(e)}")
        return 1

    log(
        f"격자 수: {stats['grids']}, 호출 수: {stats['calls']}, 실패 수: {stats['failed_grids']}"
    )
    log(
        f"  (실패 수 = 예보를 끝내 받지 못한 격자 수, 재시도 포함 실패한 호출 수: {stats.get('failed_calls', 0)})"
    )

    if not payload["courses"]:
        log("오류: 날씨를 받은 코스가 없습니다. 기존 data/weather.json 을 유지합니다.")
        return 1

    new_body = {k: payload[k] for k in ("base", "source", "courses")}
    if OUT.exists():
        try:
            with open(OUT, encoding="utf-8") as f:
                old = json.load(f)
            old_body = {k: old.get(k) for k in ("base", "source", "courses")}
        except Exception:  # noqa: BLE001
            old_body = None
        if old_body == new_body:
            log("내용 변경 없음 — data/weather.json 을 덮어쓰지 않습니다.")
            return 0

    OUT.write_text(
        json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    try:
        shown = OUT.relative_to(ROOT)
    except ValueError:
        shown = OUT
    log(f"저장: {shown} (코스 {len(payload['courses'])}개, base {payload['base']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
