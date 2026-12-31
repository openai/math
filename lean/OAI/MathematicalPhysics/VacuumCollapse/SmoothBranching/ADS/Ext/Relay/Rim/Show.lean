module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLow

/-!
# Contract for placing the caps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false

@[expose] public section

class Show [Request] [Design] [Forecast] [Block] where
  piece : Piecework

class Fit [Request] [Design] [Forecast] [Block] [Show] [PiecerAll] : Prop where
  eq : Piecer.piece .rim = Show.piece

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
