module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # A Laplace integral in the projection law -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose.Laplace

open MeasureTheory Set Real
open scoped ENNReal

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

private def K (a b s : ℝ) := exp (-(a^2) / (2*s^2) - b^2*s^2/2)

private theorem swap :
    ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (b * K a b s) =
      ∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((a / s^2) * K a b s) := by
  let f (s) := (a / b) / s
  have df s (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (-(a/b) / s^2) (Ioi 0) s := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using! (hasDerivAt_const s (a/b)).div (hasDerivAt_id' s) (mem_Ioi.mp hs).ne'
  have hf s (hs : 0 < s) : 0 < f s := by unfold f; positivity
  have h : Function.Involutive f := by
    intro s
    exact div_div_cancel₀ (by positivity)
  have he : f '' Ioi 0 = Ioi 0 :=
    subset_antisymm (image_subset_iff.mpr hf) (fun s hs => ⟨f s, hf s hs, h s⟩)
  conv_lhs => rw [← he,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi df h.injective.injOn]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' := mem_Ioi.mp hs
  have hK : K a b (f s) = K a b s := by
    unfold K f; congr 1; field_simp; ring
  rw [hK, ← ENNReal.ofReal_mul (abs_nonneg _), neg_div, abs_neg, abs_of_pos (by positivity)]
  congr 1
  field_simp

private theorem onto : (fun s => b*s - a/s) '' Ioi (0:ℝ) = univ := by
  refine eq_univ_of_forall fun x => ?_
  let d := x^2 + 4*a*b
  have hd : 0 ≤ d := by unfold d; positivity
  let s := (x + √d) / (2*b)
  have h : x^2 < (√d)^2 := by
    rw [sq_sqrt hd]
    exact lt_add_of_pos_right _ (by positivity)
  have hs : 0 < s := div_pos (by nlinarith [sqrt_nonneg d]) (by positivity)
  refine ⟨s, hs, ?_⟩
  change b*s - a/s = x
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hs.ne']
  dsimp [s]
  field_simp
  linear_combination sq_sqrt hd

private theorem sum :
    (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal (b * K a b s)) +
      (∫⁻ s in Ioi (0:ℝ), ENNReal.ofReal ((a / s^2) * K a b s)) =
    ENNReal.ofReal (√(2*π) * exp (-a*b)) := by
  let f (s) := b*s - a/s
  have df s (hs : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt f (b + a/s^2) (Ioi 0) s := by
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, neg_div] using! ((hasDerivAt_id' s).const_mul b).sub
      ((hasDerivAt_const s a).div (hasDerivAt_id' s) (mem_Ioi.mp hs).ne')
  have hf : StrictMonoOn f (Ioi 0) := by
    intro s hs t _ h
    exact sub_lt_sub (mul_lt_mul_of_pos_left h hb) (div_lt_div_of_pos_left ha hs h)
  let g (x : ℝ) := exp (-(1/2) * x^2) * exp (-a*b)
  have hg : ∫⁻ x, ENNReal.ofReal (g x) = ENNReal.ofReal (√(2*π) * exp (-a*b)) := by
    have hi : Integrable g :=
      (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => by unfold g; positivity)]
    unfold g
    rw [integral_mul_const, integral_gaussian, show π/(1/2) = 2*π by ring]
  conv_rhs => rw [← hg, ← setLIntegral_univ, ← onto ha hb]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi df hf.injOn,
    ← lintegral_add_left (by unfold K; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' := mem_Ioi.mp hs
  have hK : g (f s) = K a b s := by
    unfold g f K
    rw [← exp_add]
    congr 1; field_simp; ring
  rw [hK, ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), add_mul,
    ENNReal.ofReal_add (by unfold K; positivity) (by unfold K; positivity)]

/-- Integral in a form adapted to the projection density calculation. -/
public theorem integral :
    ∫⁻ s in Ioi (0:ℝ),
      ENNReal.ofReal (2 * (a / s^2) * exp (-(a^2)/(2*s^2) - b^2*s^2/2)) =
    ENNReal.ofReal (√(2*π) * exp (-a*b)) := by
  rw [← sum ha hb, swap ha hb, ← lintegral_add_left (by unfold K; fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have h : 0 ≤ a/s^2 * K a b s := by unfold K; positivity
  rw [← ENNReal.ofReal_add h h, ← two_mul, mul_assoc]
  rfl

end OAI.NumberTheory.Langlands.Bose.Laplace
