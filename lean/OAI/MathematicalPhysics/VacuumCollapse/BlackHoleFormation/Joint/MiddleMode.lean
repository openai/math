module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchStrong

/-!
We use the strong-end mode (for the extra regularity on scri, while
retaining perturbations in the required topology). Inside an SB run
the following class tags that choice for assembly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint

set_option autoImplicit false

open SmoothBranching

public class ModeStrong [LaunchMode] : Prop where
  eq : LaunchMode.strong = true

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint
