module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Subharmonic.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AreaControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jensen.Submean


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV

open _root_.CategoryTheory CategoryTheory Vol Paired ArcCat MeasureTheory Filter Potential
open scoped ENNReal

variable {P : Probe} [P.Saturated]

section
variable {F : plane P}

lemma Bounds.normalizes (h : Bounds F)
    {f : ℂ → ℝ} (hf : AEStronglyMeasurable f volume)
    (hle : ∀ z, ‖f z‖ₑ ≤ absSum F z) : Normalized f := by
  obtain ⟨_, hg⟩ := h.growth
  obtain ⟨_, hd⟩ := h.decay
  exact .area_control hf hle ((eventually_ge_atTop 0).mono hg) (by norm_num) hd

lemma Bounds.normalized (h : Bounds F) : Normalized (Φ F) := by
  refine h.normalizes
    (locallyIntegrableOn_univ.mp h.curvature.locallyIntegrable).aestronglyMeasurable
    (fun z => enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_))
  simpa [← ofReal_norm, Real.norm_eq_abs, abs_zpow] using Jensen.enorm_toReal_le (u F i z)

lemma Bounds.majorant (h : Bounds F) : Normalized (fun z => (absSum F z).toReal) := by
  have hm : Measurable (absSum F) :=
    Measurable.tsum fun j => Jensen.continuous_eabs.measurable.comp (h.subharmonic j).measurable
  exact h.normalizes hm.ennreal_toReal.aestronglyMeasurable (fun _ => enorm_ennreal_toReal_le _)

end

variable (A : Pair (Entire (Ban ℂ P)) ℤ)

lemma Φ_of_entire : Φ (A.map (ofEntire ⊤)) = Jensen.pot A.blocks.p := by
  funext z
  simp_rw [Φ, u_of_entire]; rfl

lemma absSum_of_entire : absSum (A.map (ofEntire ⊤)) = Jensen.absSum A.blocks.p := by
  funext z
  simp_rw [absSum, u_of_entire]; rfl

lemma diff_of_entire (t j) :
    diff (A.map (ofEntire ⊤)) t j = (ofEntire ⊤).map ((A.blocks - Blocks.basic _).get t j) := by
  rw [← Blocks.map_get, Blocks.map_sub, Blocks.map_basic]; rfl

lemma column_of_entire (t j) : Column (diff (A.map (ofEntire ⊤)) t j) := by
  rw [diff_of_entire]
  exact column_ofEntire ..

lemma expands_of_entire (D : Germ.Disk) (t j) :
    (expands D (on_top D)).map (diff (A.map (ofEntire ⊤)) t j) =
      ((Entire.center D.c D.r).map ((A.blocks - Blocks.basic _).get t j)).series := by
  rw [diff_of_entire, expands_ofEntire]; rfl

lemma totalCost_of_entire : totalCost (A.map (ofEntire ⊤)) = Jensen.jointCost A.blocks.p := by
  funext z r
  unfold totalCost Jensen.jointCost
  simp_rw [diff_of_entire, atPt, eval_ofEntire]
  refine tsum_congr (fun j => ?_)
  rw [← (Entire.eval z).map_id, ← Functor.map_sub]; rfl

variable {A}

lemma Regularity.subharmonic_entire (h : Regularity (A.map (ofEntire ⊤))) (j) :
    Subharmonic (Jensen.ld (A.blocks.p j)) := by
  rw [← u_of_entire]
  exact h.subharmonic j

lemma Regularity.copolar_entire (h : Regularity (A.map (ofEntire ⊤))) :
    ∃ g : ℂ → EReal, Subharmonic g ∧ (∀ᵐ z ∂volume, g z ≠ ⊥) ∧
      ∀ z, g z ≠ ⊥ → Jensen.Regular A.blocks.p z := by
  obtain ⟨_, hg, hb, hok⟩ := h.polar
  refine ⟨_, hg, hg.ae_ne_bot hb, fun z hz => ?_⟩
  rw [Jensen.regular_iff, ← absSum_of_entire]
  exact (hok z hz).1

lemma Regularity.ae_regular_entire (h : Regularity (A.map (ofEntire ⊤))) :
    ∀ᵐ z ∂volume, Jensen.Regular A.blocks.p z :=
  let ⟨_, _, he, hok⟩ := h.copolar_entire
  he.mono hok

lemma Regularity.curvature_entire (h : Regularity (A.map (ofEntire ⊤))) :
    HasCurvature (Jensen.pot A.blocks.p) (Jensen.potMass A.blocks.p) := by
  rw [← Φ_of_entire, ← μ_of_entire]
  exact h.curvature

lemma Bounds.majorant_entire (h : Bounds (A.map (ofEntire ⊤))) :
    Normalized (fun z => (Jensen.absSum A.blocks.p z).toReal) := by
  rw [← absSum_of_entire]; exact h.majorant

lemma Bounds.normalized_entire (h : Bounds (A.map (ofEntire ⊤))) :
    Normalized (Jensen.pot A.blocks.p) := by
  rw [← Φ_of_entire]; exact h.normalized

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PV
