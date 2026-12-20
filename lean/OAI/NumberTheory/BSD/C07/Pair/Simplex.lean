module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public section
noncomputable section
open Set MeasureTheory

namespace OAI.NumberTheory.BSD.C07

/-- Volume of the standard nonnegative simplex in dimension `n` at budget `x`. -/
@[expose]
def simplex (n : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ n / (n.factorial : ℝ) else 0

lemma simplex_of_neg (n : ℕ) {x : ℝ} (hx : x < 0) : simplex n x = 0 :=
  ite_eq_right hx.not_ge

lemma simplex_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    simplex n x = x ^ n / (n.factorial : ℝ) :=
  ite_eq_left hx

lemma simplex_nonneg (n : ℕ) (x : ℝ) : 0 ≤ simplex n x := by
  unfold simplex
  split_ifs
  · positivity
  · exact le_rfl

lemma simplex_monotone (n : ℕ) : Monotone (simplex n) := by
  intro x y h
  rcases lt_or_ge x 0 with hx|hx
  · rw [simplex_of_neg _ hx]
    apply simplex_nonneg
  · rw [simplex_of_nonneg _ hx, simplex_of_nonneg _ (hx.trans h)]
    gcongr

lemma simplex_measurable (n : ℕ) : Measurable (simplex n) :=
  (simplex_monotone n).measurable

lemma simplex_zero (x : ℝ) : simplex 0 x = if 0 ≤ x then 1 else 0 := by
  simp [simplex]

lemma simplex_eq {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    simplex n x = (max x 0)^n / (n.factorial : ℝ) := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [simplex_of_neg _ hx, max_eq_right hx.le, zero_pow hn, zero_div]
  · rw [simplex_of_nonneg _ hx, max_eq_left hx]

lemma simplex_eq_zero_of_nonpos {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    simplex n x = 0 := by
  rw [simplex_eq hn, max_eq_right hx, zero_pow hn, zero_div]

lemma simplex_one (x : ℝ) : simplex 1 x = max x 0 := by
  simpa using simplex_eq one_ne_zero x

lemma simplex_continuous {n : ℕ} (hn : n ≠ 0) : Continuous (simplex n) := by
  rw [show simplex n = _ from funext (simplex_eq hn)]
  fun_prop

lemma simplex_scale (n : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    simplex n (c * x) = c ^ n * simplex n x := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [simplex_of_neg _ (mul_neg_of_pos_of_neg hc hx), simplex_of_neg _ hx, mul_zero]
  · rw [simplex_of_nonneg _ (mul_nonneg hc.le hx), simplex_of_nonneg _ hx, mul_pow, mul_div_assoc]

lemma integral_zero_simplex (n : ℕ) (x : ℝ) :
    (∫ y in 0..x, simplex n y) = simplex (n+1) x := by
  rcases lt_or_ge x 0 with hx|hx
  · calc
      _ = ∫ _y in 0..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_uIoo
        rw [uIoo_of_ge hx.le]
        exact fun y hy => simplex_of_neg _ hy.2
      _ = _ := by simp [simplex_of_neg _ hx]
  · calc
      _ = ∫ y in 0..x, y^n / (n.factorial : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx]
        exact fun y hy => simplex_of_nonneg _ hy.1
      _ = _ := by
        rw [intervalIntegral.integral_div, integral_pow, simplex_of_nonneg _ hx]
        simp [Nat.factorial_succ, div_div]

lemma integral_simplex (n : ℕ) (a b : ℝ) :
    (∫ y in a..b, simplex n y) = simplex (n+1) b - simplex (n+1) a := by
  rw [← integral_zero_simplex, ← integral_zero_simplex,
    eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (simplex_monotone n).intervalIntegrable
    (simplex_monotone n).intervalIntegrable

lemma integral_simplex_affine (n : ℕ) {l : ℝ} (hl : l ≠ 0) (e a b : ℝ) :
    (∫ u in a..b, simplex n (e - l*u)) =
      (simplex (n+1) (e - l*a) - simplex (n+1) (e - l*b)) / l := by
  rw [intervalIntegral.integral_comp_sub_mul _ hl, integral_simplex, smul_eq_mul, ← div_eq_inv_mul]

lemma integral_simplex_step (n : ℕ) {x H : ℝ} (hx : x ≤ H) :
    (∫ q in 0..H, simplex n (x - q)) = simplex (n+1) x := by
  rw [intervalIntegral.integral_comp_sub_left, integral_simplex,
    simplex_eq_zero_of_nonpos (Nat.succ_ne_zero n) (sub_nonpos.mpr hx), sub_zero, sub_zero]

end OAI.NumberTheory.BSD.C07
