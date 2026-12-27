module
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Real weight at q -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight

/-- Weight from a single complex absolute value, for **arithmetic** action.
With this sign, `q⁻¹` has weight 2. Values at `z=0` not meaningful here. -/
def wt (q : ℕ) (z : ℂ) : ℝ :=
  -2 * Real.logb q ‖z‖

variable (q : ℕ)

@[simp] lemma wt_one : wt q 1 = 0 := by simp [wt]

lemma wt_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    wt q (z * w) = wt q z + wt q w := by
  rw [wt, wt, wt, norm_mul, Real.logb_mul (by simpa) (by simpa), mul_add]

lemma wt_pow (z : ℂ) (n : ℕ) : wt q (z^n) = n * wt q z := by
  rw [wt, wt, norm_pow, Real.logb_pow, mul_left_comm]

lemma wt_inv (z : ℂ) : wt q z⁻¹ = - wt q z := by
  rw [wt, wt, norm_inv, Real.logb_inv, mul_neg]

lemma wt_div {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    wt q (z / w) = wt q z - wt q w := by
  rw [div_eq_mul_inv, wt_mul q hz (inv_ne_zero hw), wt_inv, sub_eq_add_neg]

lemma wt_zpow (z : ℂ) (n : ℤ) : wt q (z^n) = n * wt q z := by
  cases n with
  | ofNat n => simp [wt_pow]
  | negSucc n => simp [wt_pow, wt_inv]; ring

variable {q}

lemma wt_self (hq : 1 < q) : wt q q = -2 := by
  rw [wt, Complex.norm_natCast, Real.logb_self_eq_one (by exact_mod_cast hq), mul_one]

lemma wt_self_pow (hq : 1 < q) (n : ℕ) : wt q ((q : ℂ) ^ n) = -2 * n := by
  rw [wt_pow, wt_self hq, mul_comm]

lemma wt_self_zpow (hq : 1 < q) (n : ℤ) : wt q ((q : ℂ) ^ n) = -2 * n := by
  rw [wt_zpow, wt_self hq, mul_comm]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight
