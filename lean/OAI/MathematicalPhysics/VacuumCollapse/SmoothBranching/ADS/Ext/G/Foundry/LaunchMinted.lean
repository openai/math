module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry.LaunchFoundry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Nest.GeoNest

/-!
# From geometry to the fixed model

Reflecting proof (ADS G-end). We use the geometry in the nest,
just adding data for the Yang-Mills gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Request] [Design] [Block] [Nest] [Foundry]

/-- Relation to the fixed geometry. -/
class Minted : Prop where
  eq_stoke : model = Nest.stoke model.seed.charge model.seed.ink model.seed.pot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Foundry
