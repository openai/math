module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Spec

/-!
# Rectangle to Global

The contract combining an anchor with rectangle cartridges: through
the rectangle induction and diagonal limit, before the final exterior
graft.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G

set_option autoImplicit false

@[expose] public section

class Charge : Prop where
  exists_fuel : ∃ g₀, Anchor g₀ ∧ Fuel g₀

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G
