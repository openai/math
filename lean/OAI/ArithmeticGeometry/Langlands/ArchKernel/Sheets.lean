module

public import OAI.ArithmeticGeometry.Langlands.ArchKernel.Circle

/-!
# Sheet measures and their marginals
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.ArchKernel

open MeasureTheory.Langlands NumberTheory.Langlands

open _root_.MeasureTheory
open scoped ENNReal

instance : SigmaFinite plus := by unfold plus; infer_instance

instance : SigmaFinite minus := by unfold minus; infer_instance

def plusRadial (x : ℝ) : ℝ :=
  Real.exp (-|x| / 2) / (1 - Real.exp (-|x|))

lemma plusRadial_nonneg (x) : 0 ≤ plusRadial x :=
  div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by simp)))

@[fun_prop] lemma measurable_plusRadial : Measurable plusRadial := by unfold plusRadial; fun_prop

private lemma radial {f : ℝ × Circle → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hc : ∀ x, x ≠ 0 → Continuous (fun u ↦ f (x, u)))
    (g : ℝ → ℝ) (he : ∀ x, x ≠ 0 → ∫ u, f (x, u) ∂(haarProb Circle) = g x) :
    Measure.map Prod.fst
      ((volume.prod (haarProb Circle)).withDensity fun z ↦ ENNReal.ofReal (f z)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext; simp,
    ← Measure.restrict_prod_eq_prod_univ, lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ne (volume.restrict s) 0] with x hx
  exact (ofReal_integral_eq_lintegral_ofReal
    ((hc x hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (ae_of_all _ (fun u ↦ hf0 _))).symm.trans (congrArg _ (he x hx))

lemma plus_map_time :
    plus.map (fun z ↦ z.1.toAdd) = volume.withDensity (fun x ↦ ENNReal.ofReal (plusRadial x)) :=
  radial (f := fun z ↦ plusDensity z.1 z.2) (by fun_prop) (fun _ ↦ plusDensity_nonneg _ _)
    (fun _ ↦ continuous_plusDensity) _ (fun _ ↦ integral_plusDensity)

lemma minus_map_time :
    minus.map (fun z ↦ z.1.toAdd) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (minusDensity x)) :=
  radial (f := fun z ↦ minusDensity z.1) (by fun_prop) (fun _ ↦ (minusDensity_pos _).le)
    (fun _ _ ↦ by fun_prop) _ (fun _ _ ↦ by simp)

private lemma preserving_sheet {f : TimeGroup Circle → ℝ} (hf : Measurable f)
    {g} (hg : MeasurePreserving g (TimeGroup.kappa Circle) (TimeGroup.kappa Circle))
    (he : ∀ z, f (g z) = f z) :
    MeasurePreserving g
      ((TimeGroup.kappa Circle).withDensity fun z ↦ ENNReal.ofReal (f z))
      ((TimeGroup.kappa Circle).withDensity fun z ↦ ENNReal.ofReal (f z)) := by
  refine ⟨hg.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hg.measurable hs, withDensity_apply _ (hg.measurable hs),
    withDensity_apply _ hs]
  simpa only [he, hg.map_eq] using (setLIntegral_map (μ := TimeGroup.kappa Circle) hs
    hf.ennreal_ofReal hg.measurable).symm

lemma preserving_plus {g}
    (hg : MeasurePreserving g (TimeGroup.kappa Circle) (TimeGroup.kappa Circle))
    (ht : ∀ z, |(g z).1.toAdd| = |z.1.toAdd|)
    (hu : ∀ z, (g z).2 = z.2 ∨ (g z).2 = z.2⁻¹) : MeasurePreserving g plus plus := by
  apply preserving_sheet _ hg
  · intro z
    rw [← plusDensity_abs, ht, plusDensity_abs]
    rcases hu z with h|h
    · rw [h]
    · rw [h, plusDensity_inv]
  · apply measurable_plusDensity
    · exact measurable_fst
    · exact measurable_snd

lemma preserving_minus {g}
    (hg : MeasurePreserving g (TimeGroup.kappa Circle) (TimeGroup.kappa Circle))
    (ht : ∀ z, |(g z).1.toAdd| = |z.1.toAdd|) : MeasurePreserving g minus minus := by
  apply preserving_sheet _ hg
  · intro z; rw [← minusDensity_abs, ht, minusDensity_abs]
  · exact (continuous_minusDensity.comp continuous_fst.toAdd).measurable

end OAI.ArithmeticGeometry.Langlands.ArchKernel
