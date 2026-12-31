module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Checkpoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# A fixed model for the nominal exterior

Reflecting proof, ADS chapter G.

In block variables: the *fixed* model has the fields we want to
match (to flat error) in constructing an exact exterior. It does
not depend on the choice of test frequency for launch or test
height. We'll show it is prepared: the first checkpoint of the
exact exterior iteration is available.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false

@[expose] public section
noncomputable section

class Foundry [Request] [Design] [Block] where
  model : Model

namespace Foundry

variable [Request] [Design] [Block] [Foundry]

class OK : Prop where
  good : model.Good

class Prepared : Prop where
  prepared : model.Prepared

end Foundry

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
