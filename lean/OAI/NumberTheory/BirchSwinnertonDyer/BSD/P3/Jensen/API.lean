module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Sector


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P3.Jensen

open Vol
open Potential _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter MeasureTheory
open scoped ENNReal Topology

open Metric Asymptotics

universe u v

theorem bounds : ∃ C : ℝ, Bounds.{u,v} C := by
  exact Impl.bounds

lemma normalized_mono {f g : ℂ → ℝ} (hf : Normalized f)
    (hg : AEStronglyMeasurable g volume) (h : ∀ᵐ z ∂volume, |g z| ≤ |f z|) :
    Normalized g := by
  have hh (z : ℂ) (r : ℝ) :
      ‖∫ x in closedBall z r, |g x|‖ ≤ ‖∫ x in closedBall z r, |f x|‖ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    refine le_trans (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
      (hf.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall z r)).abs
      (ae_restrict_of_ae h)) (le_abs_self _)
  refine ⟨hf.locallyIntegrable.mono hg h, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hf.growth
    exact ⟨n, (isBigO_of_le _ (hh 0)).trans hn⟩
  · obtain ⟨θ, hθ, h⟩ := hf.decay
    exact ⟨θ, hθ, (isBigO_of_le _ (fun r : ℝ ↦ hh r (θ*r))).trans_isLittleO h⟩

variable {P : Probe.{u}} [P.Saturated]

namespace Sector
section

variable {ι : Type v} [Countable ι]
  {X : ι → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i}

theorem conclusion (h : Sector f) : Global f := by
  exact Impl.conclusion h

theorem ae_regular (h : Sector f) : ∀ᵐ z ∂volume, Regular f z := h.conclusion.ae

theorem exists_regular (h : Sector f) : ∃ z, Regular f z := h.ae_regular.exists

theorem exists_ld_ne_bot (h : Sector f) (i : ι) :
    ∃ z, ld (f i) z ≠ ⊥ :=
  h.exists_regular.imp fun _ hz ↦ hz.ne_bot i

theorem curvature_ld (h : Sector f) (i : ι) :
    HasCurvature (fun z ↦ (ld (f i) z).toReal) (.ofMeasure (riesz (ld (f i)))) :=
  (h.subharmonic i).hasCurvature (h.exists_ld_ne_bot i)

theorem mass_lt_top (h : Sector f) {K : Set ℂ} (hK : IsCompact K) :
    ∑' i, riesz (ld (f i)) K < ∞ := by
  rw [← Measure.sum_apply _ hK.measurableSet]
  exact h.conclusion.curvature.finite.pos hK (Set.subset_univ _)

theorem normalized_of_le (h : Sector f) {g : ℂ → ℝ}
    (hg : AEStronglyMeasurable g volume)
    (hb : ∀ z, Regular f z → ‖g z‖ₑ ≤ absSum f z) :
    Normalized g := by
  refine normalized_mono h.conclusion.majorant hg ?_
  filter_upwards [h.ae_regular] with z hz
  have := ENNReal.toReal_mono (regular_iff.mp hz).ne (hb z hz)
  exact this.trans (le_abs_self _)

theorem normalized_ld (h : Sector f) (i : ι) :
    Normalized (fun z ↦ (ld (f i) z).toReal) := by
  apply h.normalized_of_le (h.subharmonic i).measurable_toReal.aestronglyMeasurable
  exact fun z _ ↦ (enorm_toReal_le _).trans
    (ENNReal.le_tsum (f := fun j => (ld (f j) z).abs) i)

theorem normalized_sum (h : Sector f) :
    Normalized (fun z ↦ ∑' i, (ld (f i) z).toReal) := by
  apply h.normalized_of_le (Measurable.tsum fun i ↦
    (h.subharmonic i).measurable_toReal).aestronglyMeasurable
  intro z _
  exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun _ ↦ enorm_toReal_le _)

theorem tendsto_sum (h : Sector f) {z : ℂ} (hz : Regular f z) :
    Tendsto (fun w ↦ ∑' i, (ld (f i) w).toReal)
      (ap z) (𝓝 (∑' i, (ld (f i) z).toReal)) := by
  obtain ⟨g, hg, hg', e⟩ := h.conclusion.polar
  have l := hg.tendsto_toReal_ap ((hg' z).mpr hz)
  rw [e z hz, EReal.toReal_coe] at l
  apply l.congr'
  filter_upwards [ap_le_ae z h.ae_regular] with w hw
  rw [e w hw, EReal.toReal_coe]

end

variable {X : ℤ → Entire (Ban ℂ P)} {f : ∀ i, X i ⟶ X i}

theorem normalized (h : Sector f) : Normalized (pot f) :=
  h.normalized_of_le (measurable_pot h.nuc).aestronglyMeasurable fun z _ ↦ pot_le f z

theorem eval (h : Sector f) {K : Set ℂ} (hK : IsCompact K) :
    (potMass f).eval K = ∑' i, (-1)^(i+1) * (riesz (ld (f i))).real K :=
  potMass_eval f hK.measurableSet (h.mass_lt_top hK)

theorem hasCurvature (h : Sector f) : HasCurvature (pot f) (potMass f) := by
  have e : potMass f = Mass.ofMeasure (potMass f).pos - Mass.ofMeasure (potMass f).neg := by
    ext <;> simp
  rw [e]
  have a := h.reindex (Subtype.val_injective (p := Odd))
  have b := h.reindex (Subtype.val_injective (p := Even))
  apply (a.conclusion.curvature.sub b.conclusion.curvature).congr
  exact aeOn_univ.mpr (h.ae_regular.mono fun _ hz ↦ hz.pot_eq.symm)

theorem tendsto_pot (h : Sector f) {z : ℂ} (hz : Regular f z) :
    Tendsto (pot f) (ap z) (𝓝 (pot f z)) := by
  rw [hz.pot_eq]
  have a := Subtype.val_injective (p := fun i : ℤ ↦ Odd i)
  have b := Subtype.val_injective (p := fun i : ℤ ↦ Even i)
  apply (((h.reindex a).tendsto_sum (hz.reindex a)).sub
    ((h.reindex b).tendsto_sum (hz.reindex b))).congr'
  exact ap_le_ae z (h.ae_regular.mono fun _ hw ↦ hw.pot_eq.symm)

end Sector
end BSD.P3.Jensen

end
end OAI.NumberTheory.BirchSwinnertonDyer
