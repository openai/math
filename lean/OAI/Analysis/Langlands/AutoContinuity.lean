module

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Automatic continuity for integral families

Tool for passing from dense test data to more general data in the overlap
of convergence of local Rankin–Selberg integrals (Paper 6).
-/

public section

open Filter MeasureTheory Topology

namespace OAI.Analysis.Langlands

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]

lemma lowerSemicontinuous_lintegral {f : E → X → ENNReal}
    (hm : ∀ v, AEMeasurable (f v) μ)
    (hc : ∀ᵐ x ∂μ, LowerSemicontinuous (f · x)) :
    LowerSemicontinuous (fun v => ∫⁻ x, f v x ∂μ) := by
  refine lowerSemicontinuous_iff_le_liminf.mpr fun v =>
    le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hm)
  exact hc.mono fun x hx => lowerSemicontinuous_iff_le_liminf.mp hx v

lemma lowerSemicontinuous_integral {f : E → X → ℝ}
    (hi : ∀ v, Integrable (f v) μ)
    (hf : ∀ v, 0 ≤ᵐ[μ] f v)
    (hc : ∀ᵐ x ∂μ, LowerSemicontinuous (f · x)) :
    LowerSemicontinuous (fun v => ∫ x, f v x ∂μ) := by
  have h : LowerSemicontinuous (fun v => ENNReal.ofReal (∫ x, f v x ∂μ)) := by
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hi _) (hf _)]
    apply lowerSemicontinuous_lintegral (fun v => (hi v).aemeasurable.ennreal_ofReal)
    exact hc.mono fun x hx =>
      ENNReal.continuous_ofReal.comp_lowerSemicontinuous hx ENNReal.ofReal_mono
  intro v b hb
  obtain hb' | hb' := lt_or_ge b 0
  · exact Eventually.of_forall fun v => hb'.trans_le (integral_nonneg_of_ae (hf v))
  exact (h v _ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb').mpr hb)).mono fun _ =>
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb').mp

variable (𝕜 : Type*) [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [BarrelledSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f : E → X → F}

lemma continuous_integral_norm_barrelled
    (hadd : ∀ v w x, f (v + w) x = f v x + f w x)
    (hsmul : ∀ (c : 𝕜) v x, f (c • v) x = c • f v x)
    (hc : ∀ᵐ x ∂μ, Continuous (f · x))
    (hi : ∀ v, Integrable (f v) μ) :
    Continuous (fun v => ∫ x, ‖f v x‖ ∂μ) := by
  have h0 (x) : f 0 x = 0 := by simpa using hsmul 0 0 x
  let p : Seminorm 𝕜 E := Seminorm.ofSMulLE (fun v => ∫ x, ‖f v x‖ ∂μ)
    (by simp [h0])
    (fun v w => by
      rw [← integral_add (hi v).norm (hi w).norm]
      apply integral_mono (hi _).norm ((hi v).norm.add (hi w).norm)
      intro x
      dsimp only [Pi.add_apply]
      rw [hadd]
      exact norm_add_le _ _)
    (fun c v => by simp [hsmul, norm_smul, integral_const_mul])
  apply p.continuous_of_lowerSemicontinuous
  exact lowerSemicontinuous_integral (fun v => (hi v).norm)
    (fun _ => Eventually.of_forall fun _ => norm_nonneg _)
    (hc.mono fun _ hx => hx.norm.lowerSemicontinuous)

variable [IsTopologicalAddGroup E] [NormedSpace ℝ F]

/-- Automatic continuity of integrals of a pointwise continuous linear
family on a barrelled first countable domain. -/
lemma continuous_integral_barrelled
    (hadd : ∀ v w x, f (v + w) x = f v x + f w x)
    (hsmul : ∀ (c : 𝕜) v x, f (c • v) x = c • f v x)
    (hc : ∀ᵐ x ∂μ, Continuous (f · x))
    (hi : ∀ v, Integrable (f v) μ) :
    Continuous (fun v => ∫ x, f v x ∂μ) := by
  have h0 (x) : f 0 x = 0 := by simpa using hsmul 0 0 x
  refine continuous_iff_continuousAt.mpr fun w =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have ht : Tendsto (fun v => ∫ x, ‖f (v - w) x‖ ∂μ) (𝓝 w) (𝓝 0) := by
    have hp := continuous_integral_norm_barrelled 𝕜 hadd hsmul hc hi
    simpa [h0] using (hp.comp' (continuous_id.sub (continuous_const (y := w)))).tendsto w
  refine squeeze_zero (fun _ => norm_nonneg _) (fun v => ?_) ht
  rw [← integral_sub (hi v) (hi w)]
  have hsub (x) : f v x - f w x = f (v - w) x :=
    sub_eq_iff_eq_add.mpr (by rw [← hadd, sub_add_cancel])
  simp_rw [hsub]
  exact norm_integral_le_integral_norm _

end OAI.Analysis.Langlands
