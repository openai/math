module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIReflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit

/-! # Reflection operators on action variables -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM
open scoped FastInstances FastInstances.Normed

def viaPhaseMat (r : Reflection) (q : S3) :=
  Pack.matrix Pack.phase Pack.phase (viaPhase r q)

def viaStateMat (r : Reflection) (q : S3) :=
  Pack.matrix Pack.state Pack.state (viaState r q)

/-- Reflection pullback operator, given the fiber matrix. -/
def pullOp {I : Type} (r : Reflection) (M : S3 → Matrix I I ℂ) : COp I I :=
  fiberOp fun _ => smatrixOp M ⊚ sreflectOp r

def reflectPhase (r : Reflection) : COp Ix.Phase Ix.Phase :=
  pullOp r (viaPhaseMat r)

def reflectState (r : Reflection) : COp Ix.State Ix.State :=
  pullOp r (viaStateMat r)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
