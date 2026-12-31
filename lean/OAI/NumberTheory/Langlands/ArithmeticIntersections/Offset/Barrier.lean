module

public import Mathlib.Analysis.Complex.Exponential
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.SmallSteps
import Mathlib.Tactic.Linarith


/-!
# A rectangle integral bound
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset

open Real

/-- Integrating the lower bound `c (H-y) d exp(y)`. -/
theorem barrier {c L H : ℝ} {f : ℝ → ℝ} (hc : 0 ≤ c) (le : L ≤ H)
    (base : c * ((H-L)*exp L) ≤ f L)
    (inc : ∀ x y, L ≤ x → x ≤ y → y ≤ H →
      c * ((H-y)*(exp y - exp x)) ≤ f y - f x) :
    c * (exp H - exp L) ≤ f H := by
  have approx (d : ℝ) (hd : 0 < d) : c * (exp H - exp L) ≤ f H + c * (exp H-exp L)*d := by
    let g := fun x => (H-x)*exp x + (exp x-exp L)*(1-d)
    have h : c * g H ≤ f H := by
      refine small_steps (P := fun x => c * g x ≤ f x) le hd (by simpa [g] using base) ?_
      intro x y hx hxy hy hs hg
      have he : exp y - exp x ≤ (y-x)*exp y := by
        have he := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
        rw [← exp_add, sub_add_cancel] at he
        linarith
      have aux : g y - g x ≤ (H-y)*(exp y-exp x) := by
        unfold g
        linarith only [he, mul_le_mul_of_nonneg_right hs
          (sub_nonneg.mpr (exp_le_exp.mpr hxy))]
      linarith only [hg, (mul_le_mul_of_nonneg_left aux hc).trans (inc x y hx hxy hy)]
    unfold g at h
    linarith only [h]
  apply le_of_forall_pos_le_add
  intro ε hε
  have h : 0 < c * (exp H - exp L) + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg hc (sub_nonneg.mpr (exp_le_exp.mpr le))) zero_lt_one
  let d := ε / (c * (exp H - exp L) + 1)
  have hd : 0 < d := div_pos hε h
  have he : d * (c * (exp H - exp L) + 1) = ε := div_mul_cancel₀ _ h.ne'
  linarith only [hd, he, approx d hd]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset
