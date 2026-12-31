module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.DressingShowcase

/-!
# Dress resources for probes after stabilizing
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stab

class Wardrobe [Costumer] [Cusp.Engine] [Tracks] [Gear.Climate] [Stadium] : Prop where
  dress {u : Arena} : u.Good → Attired u.env u.a u.s u.R u.U u.V

namespace Arena.Good
export Wardrobe (dress)
end Arena.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic
