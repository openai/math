module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastLamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Wage

/-!
# In the initializing year, with tiny width budget

Also with some room on which the quiet metric is
actually being used as nomination. This lets us
treat special quiet probes (see `Finale`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Zoom]

def warm (s' : Stagebill) := s'.i = 0 ∧ s'.b.slip.age = 0 ∧ s'.w ≤ s 650 ∧
  ∀ v x, |s'.b.hall.level x| ≤ s'.b.hall.d ^ s 610 → s'.b.nom v x = s'.b.hall.ann.gCart x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
