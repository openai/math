module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.SixthStowPullDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTuned

/-!
# Glass in aligned chart
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Packet ER

variable [Epoch] [Cur]

/-- Aligned ingredients from Eulerian. -/
def viewGlass (g : TenF) (r : Frozen) : Glass where
  g := pullTen chart g
  fr := pullFrozen chart r
  j := jac chart
  θ x := (uframe (x 0)).2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
