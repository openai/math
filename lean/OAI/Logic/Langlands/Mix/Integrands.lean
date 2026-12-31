module

public import OAI.NumberTheory.Langlands.CoreBasic
public import OAI.NumberTheory.Langlands.Length.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section

namespace OAI.Logic.Langlands.Mix

open NumberTheory.Langlands

open MeasureTheory

/-- For the comparison-image formula of WindowTensor. -/
theorem image_integrable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    (e : Eval C) (X Y : C) (d : ℝ) :
    IntervalIntegrable (fun t => (evlen e).profile X (d-t) * (evlen e).profile Y t)
      volume 0 d := by
  let l := evlen e
  have hx := l.profile_anti X
  have hy := l.profile_anti Y
  apply ((l.intervalIntegrable_profile Y 0 d).const_mul (l.profile X 0)).mono_fun
  · exact ((hx.measurable.comp (measurable_const.sub measurable_id)).mul
      hy.measurable).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => by
      change ‖l.profile X (d-t) * _‖ ≤ ‖l.profile X 0 * _‖
      rw [norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [Real.norm_of_nonneg (l.profile_nonneg ..), Real.norm_of_nonneg (l.profile_nonneg ..)]
      exact (l.profile_clamp ..).symm.trans_le (hx (le_max_right ..))

/-- For evaluated lengths under all law overrides. More generally continuous
functions of finite tuples are integrable, by the same Mathlib result. -/
theorem evaluated_integrable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    (μ : Measure (Eval C)) [IsFiniteMeasure μ] (X : C) :
    Integrable (fun e => evlen e X) μ :=
  (continuous_evlen X).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_test_integrable {E : Type*} [TopologicalSpace E]
    [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ]
    {K : Type*} (g : K → E → ℝ) (f : (K → ℝ) → ℝ)
    (hg : ∀ k, Continuous (g k)) (hf : Continuous f) :
    Integrable (fun e => f (fun k => g k e)) μ :=
  (hf.comp (continuous_pi hg)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end OAI.Logic.Langlands.Mix
