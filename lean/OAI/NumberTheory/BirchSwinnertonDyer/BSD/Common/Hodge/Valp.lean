module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Primes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Valuation.Basic

/-!
# Real additive valuation in base p
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge

variable (p : Nat.Primes) {K : Type*} [NormedField K]

def negLogNorm (x : K) : WithTop ℝ :=
  if ‖x‖ = 0 then ⊤ else ↑(-Real.log ‖x‖ / Real.log (p : ℕ))

private lemma negLogNorm_le {x y : K} :
    negLogNorm p x ≤ negLogNorm p y ↔ ‖y‖ ≤ ‖x‖ := by
  have hp := Real.log_pos (show (1 : ℝ) < (p : ℕ) by exact_mod_cast p.2.one_lt)
  unfold negLogNorm
  split_ifs with hx hy hy
  · simp [hx, hy]
  · simp [hx, show y ≠ 0 by simpa using hy]
  · simp [hy]
  · rw [WithTop.coe_le_coe, div_le_div_iff_of_pos_right hp, neg_le_neg_iff,
      Real.log_le_log_iff (lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy))
        (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))]

variable [IsUltrametricDist K]

/-- Real additive valuation normalized in base p. -/
def valp : AddValuation K (WithTop ℝ) :=
  AddValuation.of (negLogNorm p)
    (by simp [negLogNorm]) (by simp [negLogNorm])
    (by
      intro x y
      rw [min_le_iff, negLogNorm_le, negLogNorm_le, ← le_max_iff]
      exact IsUltrametricDist.norm_add_le_max _ _)
    (by
      intro x y
      by_cases hx : x = 0
      · simp [negLogNorm, hx]
      by_cases hy : y = 0
      · simp [negLogNorm, hy]
      unfold negLogNorm
      rw [_root_.ite_eq_right (norm_ne_zero_iff.mpr (mul_ne_zero hx hy)),
        _root_.ite_eq_right (norm_ne_zero_iff.mpr hx), _root_.ite_eq_right (norm_ne_zero_iff.mpr hy), norm_mul,
        Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add, add_div]
      rfl)

lemma valp_le_valp_iff {x y : K} : valp p x ≤ valp p y ↔ ‖y‖ ≤ ‖x‖ :=
  negLogNorm_le p

lemma valp_lt_valp_iff {x y : K} : valp p x < valp p y ↔ ‖y‖ < ‖x‖ :=
  not_le.symm.trans (not_congr (valp_le_valp_iff p) |>.trans not_le)

lemma valp_eq_valp_iff {x y : K} : valp p x = valp p y ↔ ‖x‖ = ‖y‖ := by
  rw [le_antisymm_iff, valp_le_valp_iff, valp_le_valp_iff, and_comm, ← le_antisymm_iff]

lemma valp_nonneg {x : K} : 0 ≤ valp p x ↔ ‖x‖ ≤ 1 := by
  simpa using valp_le_valp_iff p (x := 1) (y := x)

lemma valp_pos {x : K} : 0 < valp p x ↔ ‖x‖ < 1 := by
  simpa using valp_lt_valp_iff p (x := 1) (y := x)

lemma valp_lt_top {x : K} : valp p x < ⊤ ↔ x ≠ 0 :=
  lt_top_iff_ne_top.trans (valp p).ne_top_iff

lemma valp_of_ne_zero {x : K} (hx : x ≠ 0) :
    valp p x = ↑(-Real.log ‖x‖ / Real.log (p : ℕ)) :=
  _root_.ite_eq_right (norm_ne_zero_iff.mpr hx)

lemma valp_of_norm {x : K} (hn : ‖x‖ = (↑(p : ℕ) : ℝ)⁻¹) :
    valp p x = 1 := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn ▸ inv_ne_zero (zero_lt_one.trans hp).ne')
  rw [valp_of_ne_zero p hx, hn, Real.log_inv, neg_neg, div_self (Real.log_pos hp).ne']
  rfl

@[simp] lemma valp_p [NormedAlgebra ℚ_[p] K] : valp p (p : K) = 1 := by
  apply valp_of_norm
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge
