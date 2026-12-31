module

/-!
# Cases in calibration
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section

/-- Which upstream variant: creased case (X) or closed horizon case (A).
This flag is an input, before firmware is chosen. -/
class Fork where
  crease : Bool

class ClosedCase [Fork] : Prop where
  eq : Fork.crease = false

class CreasedCase [Fork] : Prop where
  eq : Fork.crease = true

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
