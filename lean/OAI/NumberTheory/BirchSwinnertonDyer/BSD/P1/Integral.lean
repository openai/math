module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Integrability and interchange helpers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open MeasureTheory

theorem integrable_weight : Integrable (fun y : ℝ => 1 / (1 + |y|)^2) := by
  have h : Integrable (fun y : ℝ => (1 + ‖y‖)^(-(2 : ℝ))) :=
    integrable_one_add_norm (by simp)
  refine h.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity)]
  norm_num

theorem integrable_log_weight :
    Integrable (fun y : ℝ => Real.log (2 + |y|) / (1 + |y|)^2) := by
  have h : Integrable (fun y : ℝ => (1 + ‖y‖)^(-(2 - 1/2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  refine ((integrable_weight.const_mul (Real.log 2)).add (h.div_const (1/2))).mono'
    (by apply Continuous.aestronglyMeasurable; fun_prop (disch := intro; positivity))
    (ae_of_all _ fun y => ?_)
  have he : Real.log (2 + |y|) ≤ Real.log 2 + (1 + |y|)^(1/2 : ℝ) / (1/2) := by
    refine le_trans (Real.log_le_log (by positivity)
      (show 2 + |y| ≤ 2 * (1 + |y|) by linarith [abs_nonneg y])) ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    gcongr
    exact Real.log_le_rpow_div (by positivity) (by norm_num)
  have hp : 0 ≤ Real.log (2 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (div_le_div_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [Pi.add_apply, Real.norm_eq_abs, neg_sub, Real.rpow_sub (by positivity),
    Real.rpow_two]
  ring

variable {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [CompleteSpace E]
  {F : ι → α → E} {f : α → E} {c : ι → ℝ} {g : α → ℝ}

open scoped ENNReal

theorem integrable_tsum [Countable ι] (hF : ∀ i, Integrable (F i) μ)
    (hs : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hF i).1), ?_⟩
  calc
    ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ :=
      lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (hF i).1.enorm
    _ = ENNReal.ofReal (∑' i, ∫ x, ‖F i x‖ ∂μ) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
      exact tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hF i)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

variable [NormedSpace ℝ E]

theorem integrable_hasSum_integral_norm [Countable ι]
    (hF : ∀ i, Integrable (F i) μ)
    (hs : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (f x))
    (h : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable f μ ∧ HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  have he : (fun x => ∑' i, F i x) =ᵐ[μ] f := hs.mono fun _ hx => hx.tsum_eq
  refine ⟨(integrable_tsum hF h).congr he, ?_⟩
  rw [← integral_congr_ae he]
  exact hasSum_integral_of_summable_integral_norm hF h

/-- If a summation is bounded as a product of a summable weight and an integrable
function (one null set), the integral commutes with it -- even with uncountable index. -/
theorem integrable_hasSum_integral
    (hF : ∀ i, AEStronglyMeasurable (F i) μ)
    (hs : ∀ᵐ x ∂μ, HasSum (fun i => F i x) (f x))
    (hc : Summable c) (hg : Integrable g μ)
    (hle : ∀ᵐ x ∂μ, ∀ i, ‖F i x‖ ≤ c i * g x) :
    Integrable f μ ∧ HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, f x ∂μ) := by
  let s := Function.support c
  have : Countable s := hc.countable_support.to_subtype
  have hi (i) : Integrable (F i) μ :=
    (hg.const_mul (c i)).mono' (hF i) (hle.mono fun _ h => h i)
  have hz : ∀ᵐ x ∂μ, ∀ i, c i = 0 → F i x = 0 :=
    hle.mono fun x h i hi => by simpa [hi] using h i
  have hsub : Function.support (fun i => ∫ x, F i x ∂μ) ⊆ s := by
    intro i h hi
    have : F i =ᵐ[μ] (fun _ => 0) := hz.mono fun _ hx => hx i hi
    exact h ((integral_congr_ae this).trans (integral_zero _ _))
  rw [← hasSum_subtype_iff_of_support_subset hsub]
  refine integrable_hasSum_integral_norm (F := fun i : s => F i) (fun i => hi i) ?_ ?_
  · filter_upwards [hs,hz] with x hs hz
    exact (hasSum_subtype_iff_of_support_subset
      (fun i h hi => h (hz i hi))).mpr hs
  · refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
      ((hc.subtype s).mul_right (∫ x, g x ∂μ))
    intro i
    rw [← integral_const_mul]
    exact integral_mono_ae (hi i).norm (hg.const_mul _) (hle.mono fun _ h => h i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
