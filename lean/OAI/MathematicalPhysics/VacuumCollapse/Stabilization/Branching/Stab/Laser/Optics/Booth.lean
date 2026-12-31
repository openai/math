module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Command
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Data
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics

/-!
# Preparation for reading the marks through laser deformations

Starting choices. After lane clearance we choose a mark kit, in particular
settling bridge preparations (also used by the renewal machinery), and a policy
device. The set reserved at bridges is to avoid all fast fields, even on
a fixed neighborhood. See Ho2, Xo2.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching

class Booth where
  cmd : Cal.Env → Cmd
  keep : Cal.Env → Set (V 4)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics
