module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Dropping the Schouten slot
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Set the Schouten slot of the connection to zero. -/
def forgetP : Frm TAlg →L[ℝ] Frm TAlg :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a i => ((a i).lam, (a i).e, 0, (a i).γ)
      map_add' := fun _ _ => funext fun _ => Prod.ext rfl
        (Prod.ext rfl (Prod.ext (add_zero (0 : V 4)).symm rfl))
      map_smul' := fun c _ => funext fun _ => Prod.ext rfl
        (Prod.ext rfl (Prod.ext (smul_zero c : _ = (0 : V 4)).symm rfl)) }

variable (a : Frm TAlg) (i : Fin 4)

@[simp] theorem forgetP_lam : (forgetP a i).lam = (a i).lam := rfl
@[simp] theorem forgetP_e : (forgetP a i).e = (a i).e := rfl
@[simp] theorem forgetP_p : (forgetP a i).p = 0 := rfl
@[simp] theorem forgetP_γ : (forgetP a i).γ = (a i).γ := rfl

@[simp] theorem forgetP_forgetP : forgetP (forgetP a) = forgetP a := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
