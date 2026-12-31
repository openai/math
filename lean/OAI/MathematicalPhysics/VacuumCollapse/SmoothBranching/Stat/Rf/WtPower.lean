module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Dyadic

/-!
# Weight charges and power choices for dyadic sums

* `wt_charge`: a weight can pay for transferring powers from one
  frequency to another.
* `wt_choice`: conversely, powers of weights can be realized up to
  constant by powers of frequencies.
* Versions for dyads and going to/from natural powers of weights.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf

set_option autoImplicit false

public section

open Ultra

section
open scoped FilterAll Ultra.Grow

variable {q p : Hy ℝ}

theorem wt_charge_le {Q P : ℝ} (hq : 0 < Q) (hp : 0 < P) (d : ℝ) :
    P ^ d ≤ Q ^ d * wt Q P ^ |d| := by
  rw [← div_le_iff₀' (Real.rpow_pos_of_pos hq _)]
  rcases le_total 0 d with h | h
  · rw [← Real.div_rpow hp.le hq.le, abs_of_nonneg h]
    exact Real.rpow_le_rpow (div_nonneg hp.le hq.le) (div_le_wt hq.le hp.le) h
  · rw [← inv_div, ← Real.div_rpow hq.le hp.le,
        ← Real.rpow_neg (div_nonneg hq.le hp.le), abs_of_nonpos h, wt_symm]
    exact Real.rpow_le_rpow (div_nonneg hq.le hp.le) (div_le_wt hp.le hq.le) (neg_nonneg.mpr h)

variable (hq : Ev (0 < q)) (hp : Ev (0 < p))
include hq hp

theorem wt_charge (d : ℝ) : p ^ d ≲ q ^ d * wt q p ^ |d| :=
  .of_le (hp.mono fun h => Real.rpow_nonneg h.le _) (filter_all _i => wt_charge_le ¡hq ¡hp d)

theorem wt_choice_of_bound (h : q ≲ p) (d : ℝ) :
    q ^ d * p ^ (-d) ≐ wt q p ^ (-d) := by
  have he : p / q ≐[Budget.base] wt q p := by
    unfold wt
    ugrow [h, hq, hp]
  have he' : (p / q) ^ (-d) ≐ wt q p ^ (-d) := by
    ugrow [rpow_same he (filter_all _i => div_pos ¡hp ¡hq) (wt_positive hq hp) (-d)]
  refine SameOrder.trans (.of_ev_eq ?_) he'
  filter_upwards [hq, hp] with _ hq hp
  rw [Real.div_rpow hp.le hq.le, Real.rpow_neg hq.le, div_inv_eq_mul, mul_comm]

theorem wt_choice (d : ℝ) :
    ∃ s : ℝ, q ^ s * p ^ (-s) ≐ wt q p ^ (-d) := by
  rcases show q ≲ p ∨ p ≲ q by ugrow [] with h | h
  · exact ⟨d, wt_choice_of_bound hq hp h d⟩
  · refine ⟨-d, ?_⟩
    simp only [neg_neg]
    have he := wt_choice_of_bound hp hq h d
    have ew : Ev (wt p q ^ (-d) = wt q p ^ (-d)) := .of_forall (by intro; rw [wt_symm])
    ugrow [he, ew]

theorem wt_choice_nat (j : ℕ) :
    ∃ s : ℝ, q ^ s * p ^ (-s) ≐ (wt q p ^ j)⁻¹ := by
  obtain ⟨s, h⟩ := wt_choice hq hp j
  refine ⟨s, h.trans (.of_ev_eq ?_)⟩
  filter_upwards [wt_positive hq hp] with _ g
  rw [Real.rpow_neg g.le, Real.rpow_natCast]

theorem wt_power_mono {d e : ℝ} (h : d ≤ e) :
    wt q p ^ d ≲ wt q p ^ e :=
  .of_le ((wt_positive hq hp).mono fun g => Real.rpow_nonneg g.le _)
    ((wt_lower hq hp).mono fun g => Real.rpow_le_rpow_of_exponent_le g h)

theorem wt_power_nat {d : ℝ} {j : ℕ} (h : d ≤ j) :
    wt q p ^ d ≲ wt q p ^ j := by
  simpa only [Real.rpow_natCast] using wt_power_mono hq hp h

end

namespace Dyad

variable [Freq] {p : Hy ℝ}
local notation "N" => Freq.N

theorem charge (hp : Dyad p) (d : ℝ) : p ^ d ≲ N ^ d * wt N p ^ |d| :=
  wt_charge Freq.huge.pos hp.pos d

theorem choice (hp : Dyad p) (d : ℝ) :
    ∃ s : ℝ, N ^ s * p ^ (-s) ≐ wt N p ^ (-d) :=
  wt_choice Freq.huge.pos hp.pos d

theorem choice_nat (hp : Dyad p) (j : ℕ) :
    ∃ s : ℝ, N ^ s * p ^ (-s) ≐ (wt N p ^ j)⁻¹ :=
  wt_choice_nat Freq.huge.pos hp.pos j

theorem wpow_mono (hp : Dyad p) {d e : ℝ} (h : d ≤ e) :
    wt N p ^ d ≲ wt N p ^ e :=
  wt_power_mono Freq.huge.pos hp.pos h

theorem wpow_nat (hp : Dyad p) {d : ℝ} {j : ℕ} (h : d ≤ j) :
    wt N p ^ d ≲ wt N p ^ j :=
  wt_power_nat Freq.huge.pos hp.pos h

theorem wpow_pos (hp : Dyad p) (j : ℕ) : Ev (0 < wt N p ^ j) :=
  hp.wpos.mono fun g => pow_pos g j

end Dyad

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf
