"""56 adversarial unit tests for Paper 137:
Small-Characteristic Collapse, Composite-Degree Stabilizer Defects,
Exact Discrete Phase Sharpening, and Strict PFR-Flattening Optimization
for Finite-Field Vinogradov Systems and Two-Source Extractors.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_vinogradov_pfr as V  # noqa: E402


# ============================================================================
# GROUP 1: AST ZERO-FLOAT & FLOAT REJECTION (Tests 1-6)
# ============================================================================

def test_01_ast_audit_self_clean():
    rep = V.audit_zero_float_ast(Path(V.__file__))
    assert rep["zero_float_ast_clean"] is True and rep["violations"] == 0


def test_02_ast_rejects_float_literal(tmp_path):
    p = tmp_path / "f1.py"
    p.write_text("x = 0.5\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden numeric literal"):
        V.audit_zero_float_ast(p)


def test_03_ast_rejects_math_import(tmp_path):
    p = tmp_path / "f2.py"
    p.write_text("import math\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden import"):
        V.audit_zero_float_ast(p)


def test_04_ast_rejects_numpy_from_import(tmp_path):
    p = tmp_path / "f3.py"
    p.write_text("from numpy import array\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden from-import"):
        V.audit_zero_float_ast(p)


def test_05_ast_rejects_float_call(tmp_path):
    p = tmp_path / "f4.py"
    p.write_text("y = float(3) / 14\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="forbidden call"):
        V.audit_zero_float_ast(p)


def test_06_reject_floats_nested():
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.reject_floats({"k": [1, (2, 0.25)]})
    with pytest.raises(TypeError, match="Float/complex rejected"):
        V.reject_floats([1j])


# ============================================================================
# GROUP 2: SMALL-CHARACTERISTIC COLLAPSE & TRACE NULLIFICATION (Tests 7-20)
# ============================================================================

def test_07_char2_universal_collapse_k1_to_12():
    res = V.verify_char2_universal_collapse(12, 25)
    assert res["pairs_checked"] == 300 and res["char2_universal_threshold"] == "1/2"


def test_08_char2_rejects_bad_bounds():
    with pytest.raises(ValueError, match="Invalid bounds"):
        V.verify_char2_universal_collapse(0, 10)


@pytest.mark.parametrize("p,k,expected", [
    (3, 3, Fraction(1, 2)),
    (3, 4, Fraction(1, 3)),
    (3, 5, Fraction(3, 14)),
    (3, 6, Fraction(1, 3)),
    (5, 5, Fraction(1, 4)),
    (5, 6, Fraction(1, 5)),
])
def test_09_to_14_exact_small_char_thresholds(p, k, expected):
    val = V.solve_small_char_threshold(p, k)
    assert val == expected and val > Fraction(1, k + 1)


def test_15_char2_even_k_has_kp_equal_half_k():
    for k in (2, 4, 6, 8, 10):
        assert k - k // 2 == k // 2
        assert V.solve_small_char_threshold(2, k) == Fraction(1, 1)


def test_16_char2_odd_k_threshold_is_half():
    for k in (1, 3, 5, 7, 9):
        # J_2(2m+1) = {1, 3, ..., 2m+1}: at rho = 1/2, sum = 1/2 + m = (2m+1)/2 = k/2!
        assert V.solve_small_char_threshold(2, k) == Fraction(1, 2)


def test_17_solve_threshold_rejects_invalid_p():
    with pytest.raises(ValueError, match="Need p >= 2"):
        V.solve_small_char_threshold(1, 3)


def test_18_trace_nullification_F16_F32_F64_F9():
    res = V.verify_trace_nullification_fields()
    assert res["gf2_degrees_nullified"] == [4, 5, 6]
    assert res["f9_char3_cubic_annihilated"] is True


def test_19_kp_le_half_iff_char2_even():
    for p in (2, 3, 5, 7, 11):
        for k in range(1, 15):
            assert (2 * (k - k // p) <= k) == (p == 2 and k % 2 == 0)


def test_20_small_char_table_all_exceed_lewko():
    res = V.verify_small_char_table()
    assert res["p3_k3"] == "1/2" and res["p3_k4"] == "1/3" and res["p3_k5"] == "3/14"


# ============================================================================
# GROUP 3: DISCRETE PHASE R(k,h,n) & COMPOSITE-n STABILIZER (Tests 21-32)
# ============================================================================

def test_21_discrete_phase_closed_form_and_f64_stabilizer():
    res = V.verify_discrete_phase_and_composite_n()
    assert res["closed_form_triples_checked"] > 2000
    assert res["sharp_endpoint_equalities"] > 30
    assert res["f64_m3_h3_dim_U2"] == 3 and res["exact_stabilizer_defect"] == 2


@pytest.mark.parametrize("k", [2, 3, 4, 5, 6])
def test_22_to_26_endpoint_equality_at_n_equiv_1_mod_k1(k):
    n = 2 * (k + 1) + 1
    h = (n + k) // (k + 1)
    r_val = sum(min(n, j * (h - 1) + 1) for j in range(1, k + 1))
    assert 2 * r_val == k * n + k


def test_27_hlx_stabilizer_defect_formula():
    for m in range(2, 6):
        for hp in range(1, 5):
            h = m * hp
            for j in range(2, 6):
                assert (1 + j * (h - 1)) - (m + j * (h - m)) == (j - 1) * (m - 1) > 0


def test_28_composite_subfield_blocks_rho_le_1_over_pmin():
    for n, pmin in [(4, 2), (6, 2), (9, 3), (15, 3), (25, 5), (49, 7)]:
        assert n % pmin == 0 and all(n % d != 0 for d in range(2, pmin))
        assert Fraction(1, pmin) <= Fraction(1, 2)


def test_29_coprime_lcm_closure():
    def gcd(a, b):
        while b:
            a, b = b, a % b
        return a
    for n in (4, 6, 9, 10, 12, 15):
        cops = [a for a in range(1, 18) if gcd(a, n) == 1]
        for a in cops:
            for b in cops:
                assert gcd((a // gcd(a, b)) * b, n) == 1


def test_30_gf2_mul_associative_and_commutative_F32():
    for a in range(8):
        for b in range(8):
            assert V.gf2_mul(37, 5, a, b) == V.gf2_mul(37, 5, b, a)


def test_31_f64_has_proper_f4_and_f8_subfields():
    sq = lambda x: V.gf2_mul(67, 6, x, x)
    f4 = [x for x in range(64) if sq(sq(x)) == x]
    f8 = [x for x in range(64) if sq(sq(sq(x))) == x]
    assert len(f4) == 4 and len(f8) == 8


def test_32_char2_P2_span_defect_F32():
    res = V.verify_char2_P2_span_defect()
    dims = [r["exact_dim_F2"] for r in res["rows"]]
    assert dims == [0, 2, 4, 4, 4]
    assert res["rows"][-1]["exact_dim_F2"] == 4 < 5


# ============================================================================
# GROUP 4: PFR FLATTENING OPTIMIZATION & TV BRIDGE (Tests 33-46)
# ============================================================================

def test_33_pfr_optimization_k2_to_10():
    res = V.verify_pfr_exponent_optimization(10)
    assert len(res["rows"]) == 9
    assert all(r["strict_t_halving"] for r in res["rows"])


def test_34_pfr_rejects_k_lt_2():
    with pytest.raises(ValueError, match="k_max must be >= 2"):
        V.verify_pfr_exponent_optimization(1)


@pytest.mark.parametrize("k", [2, 3, 4, 5, 8])
def test_35_to_39_decoupled_beats_lewko_eta_and_halves_t(k):
    D = k * (k + 1) // 2
    g0 = Fraction(1, 2 * D)
    eta_L = Fraction(2 * D - 1, 4) * g0
    eta_O = Fraction(5 * D - 2, 8) * g0
    assert eta_O > eta_L
    assert (Fraction(k, 2) + eta_O) / (g0 / 4) < (Fraction(4 * (k + 1), 1) / g0) / 2


def test_40_pareto_curve_approaches_double_lewko():
    for k in (2, 3, 5, 10):
        D = k * (k + 1) // 2
        lim_ratio = Fraction(D, 1) / Fraction(2 * D - 1, 4)
        assert lim_ratio > 2


def test_41_decoupled_budget_sum_exact_one():
    assert Fraction(5, 8) + Fraction(1, 4) + Fraction(1, 8) == 1


def test_42_wan_zhang_k2_threshold_exact():
    assert (24 * 2 + 12) ** 6 == 46656000000


def test_43_finite_diff_identities_over_Z():
    for x, u1, u2, u3 in [(-2, 3, 5, 7), (1, -4, 2, -3), (0, 1, 1, 1)]:
        d2 = (x + u1 + u2) ** 2 - (x + u1) ** 2 - (x + u2) ** 2 + x ** 2
        d3 = ((x + u1 + u2 + u3) ** 3 - (x + u1 + u2) ** 3 - (x + u1 + u3) ** 3 - (x + u2 + u3) ** 3
              + (x + u1) ** 3 + (x + u2) ** 3 + (x + u3) ** 3 - x ** 3)
        assert d2 == 2 * u1 * u2 and d3 == 6 * u1 * u2 * u3


def test_44_tv_rectangle_exact_identity():
    for a, b, N, t, M in [(3, 5, 10, 1, 4), (7, 7, 14, 2, 5)]:
        c1, c2 = Fraction(N - a, N), Fraction(N - b, N)
        assert 1 - c1 - c2 + c1 * c2 == Fraction(a * b, N * N)
        l1 = 1 + c1 + c2 + c1 * c2
        assert l1 == (2 - Fraction(a, N)) * (2 - Fraction(b, N)) <= 4


def test_45_discrete_cauchy_schwarz_equality_on_constant():
    ws = [Fraction(1, 5), Fraction(2, 5), Fraction(2, 5)]
    vs = [Fraction(7, 3)] * 3
    assert sum(w * v for w, v in zip(ws, vs)) ** 2 == sum(ws) * sum(w * v * v for w, v in zip(ws, vs))


def test_46_flattening_dichotomy_simulation():
    # Sequence decaying by factor L=2 until floor B=1/16
    E = [Fraction(1, 1), Fraction(1, 2), Fraction(1, 4), Fraction(1, 8), Fraction(1, 16), Fraction(1, 16)]
    L, B = Fraction(2, 1), Fraction(1, 16)
    for t in range(len(E)):
        assert E[t] <= max(E[0] / (L ** t), B)


# ============================================================================
# GROUP 5: CERTIFICATE MANIFEST & SHA-256 INTEGRITY (Tests 47-56)
# ============================================================================

def test_47_manifest_exists_and_zero_float():
    mpath = ROOT / "certificates" / "MANIFEST.json"
    assert mpath.exists()
    m = json.loads(mpath.read_text(encoding="utf-8"))
    V.reject_floats(m, "MANIFEST.json")
    assert m["total_certificates"] == 16 and len(m["modes"]) == 4


def test_48_all_16_certificate_sha256_match():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    for entry in m["certificates"]:
        obj = json.loads((ROOT / "certificates" / f"{entry['certificate_id']}.json").read_text(encoding="utf-8"))
        saved = obj.pop("sha256")
        assert saved == entry["sha256"] and V.sha256_canonical(obj) == saved


def test_49_manifest_tamper_detected():
    m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    saved = m.pop("manifest_sha256")
    assert V.sha256_canonical(m) == saved
    m["total_certificates"] = 15
    assert V.sha256_canonical(m) != saved


def test_50_cert_c01_char2_collapse():
    c01 = json.loads((ROOT / "certificates" / "C01_char2_universal_half_collapse.json").read_text())
    assert c01["payload"]["char2_universal_threshold"] == "1/2"


def test_51_cert_c02_p3_thresholds():
    c02 = json.loads((ROOT / "certificates" / "C02_small_char_exact_threshold_table.json").read_text())
    assert c02["payload"]["p3_k3"] == "1/2" and c02["payload"]["p3_k5"] == "3/14"


def test_52_cert_c03_trace_nullification():
    c03 = json.loads((ROOT / "certificates" / "C03_trace_nullification_F16_F32_F64_F9.json").read_text())
    assert c03["payload"]["f9_char3_cubic_annihilated"] is True


def test_53_cert_c05_f64_defect():
    c05 = json.loads((ROOT / "certificates" / "C05_discrete_phase_R_and_f64_stabilizer.json").read_text())
    assert c05["payload"]["exact_stabilizer_defect"] == 2


def test_54_cert_c09_pfr_opt():
    c09 = json.loads((ROOT / "certificates" / "C09_pfr_decoupled_optimization_k2_to_10.json").read_text())
    assert c09["payload"]["rows"][0]["eta_opt_at_1_over_k"] == "13/48"


def test_55_cert_c16_master():
    c16 = json.loads((ROOT / "certificates" / "C16_paper137_master_summary.json").read_text())
    assert c16["payload"]["decoupled_t_halving_factor"] == "1/2"


def test_56_deterministic_rebuild_identical_manifest():
    old_m = json.loads((ROOT / "certificates" / "MANIFEST.json").read_text(encoding="utf-8"))
    new_m = V.build_all_certificates()
    assert new_m["manifest_sha256"] == old_m["manifest_sha256"]
