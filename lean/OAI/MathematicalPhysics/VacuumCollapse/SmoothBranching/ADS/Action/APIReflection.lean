module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Reflection
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Pack.APIMatrix

/-!
# Reflections on phase variables

These reflections act on **perturbations**. In particular, wall reflection
acts on the connection variation with a minus sign.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

@[expose] public section
noncomputable section

open Reflection
open scoped FastInstances FastInstances.Normed

def connSign : Reflection → ℝ
  | .wall => -1
  | .inversion => 1

/-- Reflection on connection variations, including sign. -/
def viaConn (r : Reflection) (q : S3) (a : CEFE.Frm CEFE.TAlg) :=
  connSign r • turnOne turnAlg q a

def viaPhase (r : Reflection) (q : S3) (u : Phase) : Phase :=
  (viaConn r q u.a,
   -(connSign r) • turnTwo turnAlg q u.b,
   turnOne turnLor q u.c,
   turnTwo turnLor q u.F)

def viaState (r : Reflection) (q : S3) (u : State) : State :=
  (viaPhase r q u.vals,
   connSign r • turnOne (turnOne turnAlg) q u.grad)

def pullPhase (r : Reflection) := r.pull (viaPhase r)
def pullState (r : Reflection) := r.pull (viaState r)

def doublePhase := doubled (viaPhase .wall)
def doubleState := doubled (viaState .wall)

/-- Factor `s` on doubled fields (to undouble the connection sign, etc.). -/
def sideSign (p : ESU) : ℝ := if 0 ≤ ESU.z p then 1 else -1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
