module

public import OAI.Analysis.Langlands.ConvBasic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Density measures for nonnegative signals. -/

@[expose] public section
noncomputable section

namespace OAI.Analysis.Langlands
open MeasureTheory Function Filter Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- Measure with density given by the positive part of `f`. -/
def densityMeasure (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity fun x ↦ ENNReal.ofReal (f x)

theorem densityMeasure_univ (hf : Integrable f μ) (h0 : 0 ≤ f) :
    densityMeasure μ f univ = ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact (ofReal_integral_eq_lintegral_ofReal hf (.of_forall h0)).symm

theorem densityMeasure_real_univ (hf : Integrable f μ) (h0 : 0 ≤ f) :
    (densityMeasure μ f).real univ = ∫ x, f x ∂μ := by
  rw [measureReal_def, densityMeasure_univ hf h0, ENNReal.toReal_ofReal (integral_nonneg h0)]

theorem densityMeasure_finite (hf : Integrable f μ) (h0 : 0 ≤ f) :
    IsFiniteMeasure (densityMeasure μ f) :=
  ⟨by rw [densityMeasure_univ hf h0]; exact ENNReal.ofReal_lt_top⟩

theorem ae_densityMeasure_mem_support (μ : Measure X) (hf : Measurable f) :
    ∀ᵐ x ∂densityMeasure μ f, x ∈ support f := by
  rw [densityMeasure, ae_withDensity_iff hf.ennreal_ofReal]
  exact .of_forall fun x hx h ↦ hx (by rw [h, ENNReal.ofReal_zero])

theorem IsSignal.densityMeasure_compact [TopologicalSpace X] (hf : IsSignal f) :
    ∃ K, IsCompact K ∧ densityMeasure μ f Kᶜ = 0 := by
  refine ⟨_, hf.hasCompactSupport, ?_⟩
  exact (ae_densityMeasure_mem_support μ hf.measurable).mono fun _ hx ↦ subset_tsupport f hx

theorem integral_densityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : Measurable f) (h0 : 0 ≤ f) (g : X → E) :
    ∫ x, g x ∂densityMeasure μ f = ∫ x, f x • g x ∂μ := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (h0 _)]

theorem measConv_densityMeasure [Group X] (hf : Measurable f) (h0 : 0 ≤ f) (g : X → ℝ) :
    measConv (densityMeasure μ f) g = mulConv μ f g :=
  funext fun x ↦ integral_densityMeasure hf h0 (fun y ↦ g (y⁻¹ * x))

end OAI.Analysis.Langlands
