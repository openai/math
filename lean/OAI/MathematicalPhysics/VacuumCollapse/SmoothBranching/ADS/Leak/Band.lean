module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.CapsWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirrorOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsCbar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI

/-!
# Two symmetries of the bandwidths

Reality flips and the wall mirror. The cone frame symmetry here
is for the wall mirror; no statement needed for inversion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band

set_option autoImplicit false

public section

open RM Ultra Micro Action
open scoped Matrix.Norms.Elementwise

variable [Request] [Design] [Scene] [RoughAPI] [BandAPI]
variable {I : Type} [Fintype I] [Swap I] {i : Lane} {l p : Hy ℝ} {x : Hy (CField I)}

theorem cbar [BaseAPI] (hx : Band i l p x) :
    Band i l p (RM.cbar x) := by
  simp only [cbar_eq, swapOp_eq]
  exact hx.bar.rough₁ (Coeff.rough_matrixOp (.const (.const _)))

theorem wall [DecidableEq I] (hx : Band i l p x)
    {d : ℕ} {M : Reflection → S3 → Matrix I I ℂ} {R : Reflection → COp I I}
    (hr : MirrorAction d M R) :
    Band i l p (R .wall x) := by
  have hm := ((hr.coef .wall).rough_matrixOp (i := i)).mono_budget (Budget.base_le faint)
  refine (hx.mirror.rough₁ hm).congr ?_
  filter_upwards [hm.shift.l2.maps, hx.fits] with _ h hx
  rw [hr.factor, flipOp_wall]
  exact (MMaps.mul_ap h (mbd_mirrorOp (fun _ _ _ => rfl)).maps hx).symm

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak.Band
