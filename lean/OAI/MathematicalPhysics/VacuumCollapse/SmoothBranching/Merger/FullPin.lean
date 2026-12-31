module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger.Input

/-!
# Pin-region convention in the creased example

Here the pin test region is the full annulus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger

set_option autoImplicit false

@[expose] public section

class FullPinClass [PinChoice] : Prop where
  eq : PinChoice.K = World.annulus

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Merger
