module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryRecentre
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryMaps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMDeriv

/-!
# Horizontal sections, normalized to the disk
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped Matrix ContDiff Real

def horizontal (t : ℝ) (x : V 3) : V 4 := tx t ((π / 2) • x)

lemma horizontal_time (t : ℝ) (x : V 3) : horizontal t x 0 = t :=
  tx_zero ..

lemma horizontal_rad (t : ℝ) (x : V 3) :
    rad (sp (horizontal t x)) = π / 2 * rad x := by
  rw [horizontal, sp_tx, rad_smul, abs_of_pos Real.pi_div_two_pos]

lemma section_horizontal {W : Wall (flat 4)} {t : ℝ} {B : Set (V 3)}
    (h : W.Around ∞ (horizontal t '' B)) (hb : IsCompact B)
    (hs : ∀ p ∈ horizontal t '' B, Sliced (W.h.mat p)) :
    W.Section ∞ B (horizontal t) := by
  have cd (k) : Cd (flat 3) (flat 3) k (fun x => (π / 2) • x) := cd_flat_iff.mpr (by fun_prop)
  refine ⟨hb, h, cdNear_of_cd ((cd_tx t).comp (cd _)), fun x hx => ?_, fun x _ y _ e => ?_⟩
  · have jc : jac (flat 3) (flat 4) (horizontal t) x = (π / 2) • sliceIncl 3 := by
      change jac (flat 3) (flat 4) (tx t ∘ fun x => (π / 2) • x) x = _
      rw [jac_comp (M := flat 3) x (cd_tx t _) (cd _ x)]
      refine Matrix.ext_of_mulVec_single fun i => ?_
      have e : fderiv ℝ (fun x => (π / 2) • x) x = _ :=
        ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (π / 2)).fderiv
      rw [← Matrix.mulVec_mulVec, jac_tx, jac_flat_mulVec, e, smul_apply,
        Matrix.mulVec_smul, Matrix.smul_mulVec]
      rfl
    unfold Lor.first Mfd.pullback
    rw [jc, pull_smul, pull_sliceIncl]
    exact (hs _ (mem_image_of_mem _ hx)).sliceMetric_posDef.smul (by positivity)
  · have e' := congrArg sp e
    rw [horizontal, horizontal, sp_tx, sp_tx] at e'
    exact smul_right_injective _ Real.pi_div_two_pos.ne' e'

variable [Request] [Design] [Moment]

lemma launch_subset {z : Rep} : horizontal r0 '' disk ⊆ (Launch.port z).S := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨horizontal_time .., ?_⟩
  rw [horizontal_rad]
  exact mul_le_of_le_one_right Real.pi_div_two_pos.le (mem_disk.mp hx)

lemma launch_span {z : Rep} (ok : (Launch.port z).Ok ∞) :
    (Launch.port z).W.Span (horizontal r0) := by
  refine ⟨section_horizontal (ok.around.mono launch_subset) isCompact_disk ?_, ?_⟩
  · intro p hp
    have hp' := launch_subset (z := z) hp
    obtain ⟨_, h, hs⟩ := ok.around
    refine (h.good (hs hp')).sliced (fun v hv hv' => ?_)
    rw [single_one_dotProduct]
    have a := (ok.temporal _ hp').pos _ hv hv'
    change 0 < (jac (flat 4) line (fun x => x 0 - r0) p *ᵥ v) 0 at a
    rw [jac_mulVec_line, mderiv_flat,
      ((hasFDerivAt_apply (𝕜 := ℝ) 0 p).sub_const r0).fderiv] at a
    exact a
  · intro θ
    change Canvas.factor 1 (horizontal r0 θ.val) / 1 = 0
    rw [div_one, Canvas.factor, one_mul, horizontal_rad, rad_eq_one.mpr θ.property,
      mul_one, Real.cos_pi_div_two]

lemma launch_rim [Canvas.API] {z : Rep} :
    (Launch.port z).W.rim (horizontal r0) = Prod.mk r0 := by
  funext θ
  change Canvas.mark 1 (horizontal r0 θ.val) = _
  simpa only [Canvas.edge, horizontal, div_one] using Canvas.API.mark_edge zero_lt_one (r0, θ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
