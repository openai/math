module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVPairRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-! The rim radial covector points in the negative-radial direction
in expanding coordinates. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter
open scoped Topology

lemma grad_radF {x : V 4} (hx : radF (sp x) ≤ 0.175) :
    grad (fun y => radF (sp y)) x =
      -(0.015625 / rad (sp x)^2) • grad (fun y => rad (sp y)) x := by
  let f := fun y : V 4 => rad (sp y)
  have hlo : 0.089 < f x := le_rad_of_radF_le hx
  have hp : 0 < f x := lt_trans (by norm_num) hlo
  have hd : DifferentiableAt ℝ f x :=
    (differentiableAt_rad (rad_pos_iff.mp hp)).comp x (spCLM 3).differentiableAt
  have he : (fun y => radF (sp y)) =ᶠ[𝓝 x] rflip ∘ f := by
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hlo)] with y hy
    exact radF_eq (le_of_lt hy)
  have hr : HasDerivAt rflip (-(0.015625 / f x^2)) (f x) := by
    simpa [neg_div] using! (hasDerivAt_const (f x) 0.015625).div (hasDerivAt_id' (f x)) hp.ne'
  rw [grad_congr he]
  ext i
  unfold grad pd
  rw [(hr.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  simp [f, mul_comm]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
