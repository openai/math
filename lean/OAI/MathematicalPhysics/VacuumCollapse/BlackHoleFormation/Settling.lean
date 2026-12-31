module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSettling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.ExactMiddle
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.ExactEnd

/-!
# Exact area conclusions for the physical solution
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Settling

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Set Filter Physical.Area Physical.Area.Exact
open scoped Topology Matrix Matrix.Norms.Elementwise

/-- The Kerr cut area only involves integration of continuous densities
on bounded hemispheres. -/
lemma sectorial {M N : Mfd 4} {L : ℝ} {p : V 4} {g : Lor M} {U : Set M}
    {sky : Attachment M N} {c : Prop} (hs : Settling L p g U sky c) :
    Sectorial (kerrCut L p) := by
  obtain ⟨T, hT⟩ := hs
  let ρ := Kerr.Model.xPlus p
  have hp : 0 < ρ := by
    have h0 := (abs_le.mp (show |p 0| ≤ 1/100 from
      (norm_le_pi_norm p 0).trans hT.rotating.1.le)).1
    have hm : 0 < Kerr.Model.mass p := by unfold Kerr.Model.mass; linarith
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg hm (Real.sqrt_nonneg _))
  have hr : ρ < 2 := hT.width.1.trans (hT.width.2.trans (by norm_num))
  intro b
  let f : sph 2 → V 4 := fun n => Kerr.polar 0 ρ n.1
  let F := f ∘ angle b
  let J (v) := (matCL 4 2).symm (fderiv ℝ F v)
  have hf : ContDiff ℝ 1 F :=
    Kerr.contDiff_polar contDiff_const contDiff_const (sph.contDiff_param b 1)
  have cj : Continuous J :=
    (matCL 4 2).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have k : Continuous (kerrLimit L p ∘ F) := by
    refine continuous_iff_continuousAt.mpr fun v =>
      (hT.settles (F v) ?_).contDiffAt.continuousAt.comp hf.continuous.continuousAt
    rw [show Kerr.x (F v) = ρ from Kerr.x_polar 0 hr (rad_eq_one.mpr (angle b v).2)]
    exact ⟨hp, hT.width.1⟩
  refine ⟨_, ((cj.matrix_transpose.matrix_mul k).matrix_mul cj).matrix_det, fun v hv => ?_⟩
  have eq : jac (sph 2) (flat 4) f (angle b v) = J v := by
    unfold jac inCharts
    rw [sph.chart, show sph.side (angle b v) = b from hv, (sph.stereo b).right_inv (mem_univ v)]
    rfl
  rw [← eq]
  rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Settling
