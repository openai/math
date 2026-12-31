module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Raw

/-!
# Contract: the stationary model solves the Cartan equations
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
noncomputable section

open SmoothBranching

open SmoothBranching.CEFE

class Solution : Prop where
  unsplit {p z : V 4} : ‖p‖ < 1/100 → x z ∈ band → unsplitAt (raw p) z 0 = 0

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
