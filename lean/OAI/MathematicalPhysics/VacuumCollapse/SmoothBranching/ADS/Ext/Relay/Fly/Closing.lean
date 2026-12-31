module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFinale

/-!
# Completing the glider layer

The glider connector requires a special final round of checks
for clearance and pose, in addition to the other rounds like
`Unary` and `Era`. This contract covers that round.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

class Closing : Prop where
  finale [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → Finale p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
