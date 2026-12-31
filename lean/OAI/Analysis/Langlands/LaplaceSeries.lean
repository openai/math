module

public import OAI.Analysis.Langlands.FourierBasic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integrable series and Laplace transform

In particular sums of translates with weighted summable coefficients.
-/

public section
namespace OAI.Analysis.Langlands
open MeasureTheory Filter Complex
open scoped ENNReal

variable {ι E : Type*} [Countable ι] [NormedAddCommGroup E]

lemma integrable_tsum_of_summable_integral_norm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [CompleteSpace E] {F : ι → X → E}
    (hi : ∀ i, Integrable (F i) μ)
    (hs : Summable (fun i => ∫ x, ‖F i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hi i).1), hasFiniteIntegral_iff_enorm.mpr ?_⟩
  refine (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)).trans_lt ?_
  have e i : (∫⁻ x, ‖F i x‖ₑ ∂μ) = ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) := by
    rw [integral_norm_eq_lintegral_enorm (hi i).1, ENNReal.ofReal_toReal]
    exact (hasFiniteIntegral_iff_enorm.mp (hi i).2).ne
  rw [lintegral_tsum (fun i => (hi i).1.enorm)]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

variable {z : ℂ} {f : ℝ → ℂ}

lemma laplace_series {F : ι → ℝ → ℂ}
    (hi : ∀ i, LaplaceIntegrable (F i) z)
    (hs : Summable (fun i => ∫ x : ℝ, ‖exp (z*x) * F i x‖)) :
    LaplaceIntegrable (fun x => ∑' i, F i x) z ∧
      HasSum (fun i => laplace (F i) z) (laplace (fun x => ∑' i, F i x) z) := by
  let g i (x : ℝ) := exp (z*x) * F i x
  have gi i : Integrable (g i) := hi i
  have e : (fun x : ℝ => exp (z*x) • ∑' i, F i x) = fun x => ∑' i, g i x :=
    funext fun x => (tsum_mul_left).symm
  rw [LaplaceIntegrable, laplace_eq_integral (fun x => ∑' i, F i x), e]
  exact ⟨integrable_tsum_of_summable_integral_norm gi hs,
    hasSum_integral_of_summable_integral_norm gi hs⟩

lemma laplace_series_shift (hf : LaplaceIntegrable f z)
    {a : ι → ℝ} {c : ι → ℂ}
    (hs : Summable (fun i => ‖c i * exp (z * a i)‖)) :
    LaplaceIntegrable (fun x => ∑' i, c i * f (x - a i)) z ∧
      laplace (fun x => ∑' i, c i * f (x - a i)) z =
        (∑' i, c i * exp (z * a i)) * laplace f z := by
  let F i x := c i * f (x-a i)
  have hi i : LaplaceIntegrable (F i) z := (hf.comp_sub_right (a i)).const_smul _
  have e i : (∫ x : ℝ, ‖exp (z*x) * F i x‖) =
      ‖c i * exp (z * a i)‖ * ∫ x : ℝ, ‖exp (z*x) * f x‖ := by
    rw [← integral_add_right_eq_self _ (a i), ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [F, ofReal_add, mul_add, exp_add, add_sub_cancel_right]
    rw [← norm_mul]
    congr 1
    ring
  obtain ⟨h,h'⟩ := laplace_series hi (by simp_rw [e]; exact hs.mul_right _)
  refine ⟨h, h'.tsum_eq.symm.trans ?_⟩
  rw [← tsum_mul_right]
  exact tsum_congr (fun i => (laplace_const_mul (c i) (fun x => f (x - a i)) z).trans (by
    rw [laplace_comp_sub_right, smul_eq_mul, mul_assoc]))

end OAI.Analysis.Langlands
