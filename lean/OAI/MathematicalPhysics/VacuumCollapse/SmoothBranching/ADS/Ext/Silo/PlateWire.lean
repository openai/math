module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Core

/-!
# Optical plate wires at the stage milestones

These contracts provide the particular plate values in the iteration proof.
See also `Plate` and the framework in `Stage`. The last wire gives the
plate for the outgoing seal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- Incoming plate, from start-up or via checkpoint. -/
class TrayPlate where
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K

/-- After splicing near and far renewals. -/
class MixPlate where
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K

/-- Including high-radius normalization, before the passes. -/
class PassPlate where
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K

/-- After ordinary layers peeled. -/
class LastPlate where
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Plate K

/-- Outgoing. No extra parameter. -/
class OutPlate where
  p [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Plate K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
