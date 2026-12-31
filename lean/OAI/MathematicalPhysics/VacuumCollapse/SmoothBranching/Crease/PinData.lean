module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManBase

/-!
# Shared pin position between Crease and World (Engine B)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease

set_option autoImplicit false

@[expose] public section

/-- Spatial position of the limiting pin at phase zero (Va3.1). -/
class PinData where
  pin : V 3

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Crease
