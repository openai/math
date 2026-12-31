module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Command
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData

/-!
# Preparation for reading the marks through laser deformations

Starting choices. After lane clearance we choose a mark kit, in particular
settling bridge preparations (also used by the renewal machinery), and a pin
device. The set reserved at bridges is to avoid all fast fields, even on
a fixed neighborhood. See Ho2, Xo2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics

set_option autoImplicit false

@[expose] public section

class Booth where
  cmd : Cal.Env → Cmd
  keep : Cal.Env → Set (V 4)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Optics
