module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCoat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Start-up: tender

For the initial stage, we need to improve the depth of reach
before we have the actual input at which we tackle the renewal
and passes. Here are the data that enter this improvement:
a soft metric, plate, and coat for the year. The improvement
changes the metric and plate (see the PB feeds), but not the coat.

Wirings in both main and private starts. Not used after the initial stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

class Tender where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K
  f [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Coat K KC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
