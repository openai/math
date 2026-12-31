module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitFresco
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyDefs

/-!
# Pump Hessian perturbation

Needed input to dressing the empty reduction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra

def kAdd [Period] [StagePt] [RawKit] :=
  projectPhase† ⊚ (matrixOp baseMatrix ⊚ projectPhase)

def kAddSide [Period] [StagePt] [RawKit] (s : Bool) :=
  projectPhase† ⊚ (matrixOp (splitBase s) ⊚ projectPhase)

class BuildK [Request] [Design] [Scene] [Stage] [RawKit] [KitSym] : Prop where
  dag : Ev (kAdd† = kAdd)
  refl (r : Reflection) : Ev (kAdd ⊚ reflectState r = reflectState r ⊚ kAdd)
  bar : Ev (cbarMat kAdd = kAdd)
  deep : Deep kAdd
  fresco : Fresco .base kitSize kAdd kAddSide
  principal (s : Bool) : Principal .base kitSize 0 (kAddSide s) (subSym symK s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
