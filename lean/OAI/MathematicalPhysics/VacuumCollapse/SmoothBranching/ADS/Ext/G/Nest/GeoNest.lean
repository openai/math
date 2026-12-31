module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# The launch nest

AdS exact construction. This is the model after calibrating bodies,
carrying through the initial pencil and doing initial optical
normalization, but *without* the three source and gauge fields in
`Nest.stoke`. These are allowed to be changed in completing the model.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

class Nest [Request] [Design] [Block] where
  model : Model

namespace Nest

variable [Request] [Design] [Block] [Nest]

abbrev seed : Seed K := model.seed

def stoke (charge : Charges K) (ink : KV 4 → Sq 5 K) (pot : KV 4 → Potential K) : Model where
  seed := { seed with charge := charge, ink := ink, pot := pot }
  rawTicks := model.rawTicks

end Nest

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
