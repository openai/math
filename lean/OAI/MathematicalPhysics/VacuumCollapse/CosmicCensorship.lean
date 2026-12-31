module

public import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.Joint
import OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship.JointProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Proof

/-!
# Theorems I.A and I.B

Reuse the inherited
formalization of Smooth Branching.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship

set_option autoImplicit false

open SmoothBranching

/-- Paper I, both headline results. -/
public theorem joint_result : Joint :=
  of_programmable_visibility programmableVisibility newsCE

end OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
