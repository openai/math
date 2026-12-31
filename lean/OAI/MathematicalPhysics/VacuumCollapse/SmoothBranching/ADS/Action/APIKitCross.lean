module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKitCost

/-!
# Smoothing between opposite time signs

Unlike `opH`, the full operator may couple the two signs. Such
coupling is smoothing because the signs localize to very different
temporal frequencies on the supported cones, and the commutators with
the time derivative are controlled through all orders.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

public section

open RM

class KitCross [Request] [Design] [Scene] [Kit] : Prop where
  pi (m : ℝ) : Shift .base kitSize m .F .F (senseOp ⊚ opPi - opPi ⊚ senseOp)
  b (m : ℝ) : Shift .base kitSize m .F .F (senseOp ⊚ opB - opB ⊚ senseOp)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
