"""Generate 3 publication-grade 300-DPI figures for Paper 137:
Small-Characteristic Collapse, Composite-Degree Stabilizer Defects,
Exact Discrete Phase Sharpening, and Strict PFR-Flattening Optimization.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "legend.fontsize": 7.8,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def solve_rho_star(p: int, k: int) -> float:
    jp = [j for j in range(1, k + 1) if j % p != 0]
    target = Fraction(k, 2)
    if len(jp) < target:
        return 1.0
    bps = sorted({Fraction(0, 1), Fraction(1, 1)} | {Fraction(1, j) for j in jp})
    for lo, hi in zip(bps[:-1], bps[1:]):
        v_lo = sum(min(Fraction(1, 1), j * lo) for j in jp)
        v_hi = sum(min(Fraction(1, 1), j * hi) for j in jp)
        if v_lo <= target <= v_hi:
            if v_lo == v_hi:
                return float(lo)
            return float(lo + (target - v_lo) * (hi - lo) / (v_hi - v_lo))
    return 1.0


def make_fig1() -> None:
    """Small-Characteristic Vinogradov Threshold Collapse vs. Large-p 1/(k+1)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    ks = np.arange(2, 11)
    lewko = [1.0 / (k + 1) for k in ks]
    p3 = [solve_rho_star(3, int(k)) for k in ks]
    p5 = [solve_rho_star(5, int(k)) for k in ks]
    p2_odd_floor = [0.5 for _ in ks]

    ax1.plot(ks, lewko, "o-", color="#198754", linewidth=2.2, markersize=6,
             label=r"Large-$p$ ($p > k$) threshold $\rho = 1/(k+1)$ (Lewko)")
    ax1.plot(ks, p5, "^--", color="#0d6efd", linewidth=1.8, markersize=5.5,
             label=r"Characteristic $p = 5$: exact $\rho_5^*(k)$")
    ax1.plot(ks, p3, "s-.", color="#fd7e14", linewidth=2.0, markersize=6,
             label=r"Characteristic $p = 3$: exact $\rho_3^*(k)$")
    ax1.plot(ks, p2_odd_floor, "D:", color="#dc3545", linewidth=2.2, markersize=5.5,
             label=r"Char. $p = 2$: universal collapse blocks $\rho \leq 1/2$ ($\forall k$)")

    ax1.annotate(r"$p=3, k=3$: $1/2$ vs. $1/4$", xy=(3, 0.5), xytext=(4.2, 0.41),
                 arrowprops=dict(arrowstyle="->", color="#d9480f", lw=1.2),
                 fontsize=8.2, color="#d9480f", fontweight="bold")
    ax1.set_xticks(ks)
    ax1.set_ylim(0.05, 0.72)
    ax1.set_xlabel(r"Vinogradov system degree $k$")
    ax1.set_ylabel(r"Minimum blocked min-entropy rate $\rho_p^*(k)$")
    ax1.set_title(r"(a) Small-Characteristic Collapse of $\rho = 1/(k+1)$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.3)

    # Right panel: Composite-n HLX stabilizer defect (j-1)(m-1) & subfield barrier 1/p_min(n)
    ns = [4, 6, 8, 9, 10, 12, 14, 15, 25]
    pmins = [2, 2, 2, 3, 2, 2, 2, 3, 5]
    blocked = [1.0 / pm for pm in pmins]
    x = np.arange(len(ns))
    bars = ax2.bar(x, blocked, color=["#dc3545" if pm == 2 else "#fd7e14" if pm == 3 else "#0d6efd" for pm in pmins],
                   edgecolor="#222222", width=0.62)
    for bar, pm in zip(bars, pmins):
        ax2.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + 0.015, f"1/{pm}",
                 ha="center", va="bottom", fontsize=8.3, fontweight="bold")
    ax2.axhline(1 / 3, color="#198754", linestyle="--", linewidth=1.3, label=r"$k=2$ threshold $1/3$")
    ax2.axhline(1 / 4, color="#6f42c1", linestyle=":", linewidth=1.4, label=r"$k=3$ threshold $1/4$")
    ax2.set_xticks(x)
    ax2.set_xticklabels([f"$n={n}$" for n in ns], fontsize=8.3)
    ax2.set_ylim(0.0, 0.62)
    ax2.set_xlabel(r"Composite extension degree $n$ ($q = p^n$)")
    ax2.set_ylabel(r"Subfield-blocked rate $1/p_{\min}(n)$")
    ax2.set_title(r"(b) Composite-$n$ Subfield Barrier $\rho \leq 1/p_{\min}(n)$")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.93, fontsize=7.8)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_small_char_and_composite_barriers.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    """Strict PFR-Flattening Optimization: Simultaneous eta Gain & t Halving."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3), dpi=300)

    ks = np.arange(2, 11)
    eta_lewko = [(k * (k + 1) - 1) / (4 * k * (k + 1)) for k in ks]
    eta_opt = [(5 * k * (k + 1) - 4) / (16 * k * (k + 1)) for k in ks]

    ax1.plot(ks, eta_opt, "o-", color="#198754", linewidth=2.2, markersize=6.5,
             label=r"Decoupled $(5/8, 1/4, 1/8)$: $\eta_{\mathrm{opt}} = \frac{5D-2}{16D} \to 5/16$")
    ax1.plot(ks, eta_lewko, "s--", color="#dc3545", linewidth=2.0, markersize=6,
             label=r"Lewko eq. (3.2): $\eta_{\mathrm{Lewko}} = \frac{2D-1}{8D} \to 1/4$")
    ax1.fill_between(ks, eta_lewko, eta_opt, color="#d1e7dd", alpha=0.65, label=r"Simultaneous $+\frac{1}{16}$ saving gain + $2\times$ fewer $t$")

    ax1.axhline(5 / 16, color="#198754", linestyle=":", linewidth=1.2)
    ax1.axhline(1 / 4, color="#dc3545", linestyle=":", linewidth=1.2)
    ax1.set_xticks(ks)
    ax1.set_ylim(0.175, 0.34)
    ax1.set_xlabel(r"Vinogradov degree $k$ (at benchmark $\rho = 1/k$, $\gamma_0 = \frac{1}{2D}$)")
    ax1.set_ylabel(r"Power-saving exponent $\eta$")
    ax1.set_title(r"(a) Strict Gain in $\eta$ at $\rho = 1/k$ While Halving $t$")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=7.3)

    # Right panel: Pareto trade-off curve eta(theta)/eta_Lewko vs t(theta)/t_Lewko for k=2, 4, 8
    thetas = np.linspace(0.05, 0.25, 80)
    for k, col in [(2, "#0d6efd"), (4, "#198754"), (8, "#6f42c1")]:
        D = k * (k + 1) / 2.0
        eta_rat = ((1 - 2 * thetas) * D - thetas) / ((2 * D - 1) / 4.0)
        # t_opt / t_Lewko <= (1 / (4*theta)) * (1/2) = 1 / (8*theta) -> at theta=1/4 it's 1/2!
        t_rat = 1.0 / (8.0 * thetas)
        ax2.plot(t_rat, eta_rat, linewidth=2.1, color=col, label=rf"$k={k}$ ($D={int(D)}$)")

    # Mark Lewko baseline (1.0, 1.0) and decoupled (5/8, 1/4, 1/8) point at k=2 (exact t_rat=61/144 ~ 0.424, upper bound 0.5, eta_rat=13/10=1.30)
    ax2.scatter([1.0], [1.0], color="#dc3545", s=95, marker="X", zorder=6, label="Lewko eq. (3.2) baseline (1.0, 1.0)")
    ax2.scatter([61 / 144], [13 / 10], color="#198754", s=95, marker="D", zorder=6,
                label=r"Decoupled $(5/8,1/4,1/8)$ at $k=2$: $0.424\times t$ ($\leq 0.5\times$), $1.3\times\eta$")
    ax2.axvline(1.0, color="#6c757d", linestyle="--", linewidth=1.0)
    ax2.axhline(1.0, color="#6c757d", linestyle="--", linewidth=1.0)

    ax2.set_xlim(0.35, 2.55)
    ax2.set_ylim(0.90, 2.25)
    ax2.set_xlabel(r"Doubling-step ratio $t_{\mathrm{opt}} / t_{\mathrm{Lewko}}$ (smaller $\Rightarrow s^{1/2}, (s^2)^{1/4}$)")
    ax2.set_ylabel(r"Power-saving ratio $\eta_{\mathrm{opt}} / \eta_{\mathrm{Lewko}}$ (larger is better)")
    ax2.set_title(r"(b) Symmetric-Margin Curve ($\delta=\varepsilon_0=\theta\gamma_0$) vs. Decoupled Point")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95, fontsize=6.7)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_pfr_flattening_pareto_optimization.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


def make_fig3() -> None:
    """Sharpened Discrete Phase Bound R(k,h,n) & Char-2 Affine-Span Defect."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.2), dpi=300)

    # Left panel: Additive error R(k, ceil(n/(k+1)), n) - kn/2 for k=4 across n=6..30
    k = 4
    ns = np.arange(6, 31)
    excess = []
    for n in ns:
        h = (n + k) // (k + 1)
        r_val = sum(min(int(n), j * (h - 1) + 1) for j in range(1, k + 1))
        excess.append(r_val - k * n / 2.0)

    ax1.axhline(k, color="#dc3545", linestyle="--", linewidth=1.8, label=rf"Lewko bound $+k = +{k}$")
    ax1.axhline(k / 2.0, color="#198754", linestyle="-", linewidth=1.8, label=rf"Our sharp ceiling $+k/2 = +{k//2}$ (equality at $n \equiv 1$ mod 5)")
    ax1.plot(ns, excess, "o-", color="#0d6efd", linewidth=1.8, markersize=5, label=r"Exact $R(4, \lceil n/5\rceil, n) - 2n$")
    ax1.set_ylim(-6.8, 7.6)
    ax1.set_xlabel(r"Field extension degree $n$ ($k = 4$)")
    ax1.set_ylabel(r"Additive discrepancy $R(k, \lceil n/(k+1)\rceil, n) - kn/2$")
    ax1.set_title(r"(a) Exact Discrete Phase Sharpening ($+k \to +k/2$)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.2)

    # Right panel: Affine span dimension of P_2(I_h x I_h) in F_{2^5} vs odd-p Prop. 26
    hs = np.arange(1, 6)
    odd_p = [min(5, 1 + 2 * (2 * int(h) - 2)) for h in hs]
    char2_ub = [min(4, 3 * int(h) - 2) for h in hs]
    # Exact dims computed in F_{2^5} (poly 37): h=1 -> 0, h=2 -> 2 (4 values {0, 6, 18, 20}), h=3..5 -> 4
    exact_f32 = [0, 2, 4, 4, 4]

    ax2.plot(hs, odd_p, "s--", color="#0d6efd", linewidth=2.0, markersize=6.5,
             label=r"Odd $p > 2$ exact span $\min(n, 4h-3)$ (Lewko Prop. 26)")
    ax2.plot(hs, char2_ub, "^-.", color="#fd7e14", linewidth=1.9, markersize=6,
             label=r"Char-2 upper bound $\min(n-1, 3h-2)$")
    ax2.plot(hs, exact_f32, "o-", color="#dc3545", linewidth=2.2, markersize=6.5,
             label=r"Exact $\dim_{\mathbb{F}_2}\mathrm{aff}(P_2(I_h\times I_h))$ in $\mathbb{F}_{2^5}$")
    ax2.annotate(r"Global trace nullification:" + "\n" + r"$\mathrm{Tr}(z+z^2)\equiv 0 \Rightarrow \dim \leq n-1$",
                 xy=(4, 4), xytext=(2.05, 1.35),
                 arrowprops=dict(arrowstyle="->", color="#dc3545", lw=1.2),
                 fontsize=8.0, color="#842029", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", facecolor="#f8d7da", edgecolor="#dc3545"))
    ax2.set_xticks(hs)
    ax2.set_ylim(-0.3, 5.6)
    ax2.set_xlabel(r"Box dimension $h$ ($I_h \subseteq \mathbb{F}_{2^5}$, $n = 5$)")
    ax2.set_ylabel(r"$\mathbb{F}_p$-affine span dimension of $P_2(I_h \times I_h)$")
    ax2.set_title(r"(b) Characteristic-2 Quadratic Affine-Span Defect")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.2)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig3_discrete_phase_and_char2_span_defect.png", dpi=300, bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("GENERATED_3_FIGURES_PAPER137")
