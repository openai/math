module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning

/-!
# After the near and far amendments

Combining changes to the Hamiltonian in the two renewal regions. The
old stamps stay valid, and we keep axial symmetry even on the transition
band at points where we already had it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Silo Stage Stage.Scenario D.Tail

variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [AlmanacTables]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

class Loom [Script] [Cast] [TrayPlate] [CapeHands] [Room.Far] [MixPlate] : Prop where
  mix [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    MixPlate.p = blend TrayPlate.p CapeHands.heat Room.Far.heat
  clad [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Clad ((y).x*c 99.95) hall y MixPlate.p
  axial [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    ∀ z ∈ slit, hall.R z.1 ≤ 11/100 → AxialAt (TrayPlate.p v).H z → AxialAt (MixPlate.p v).H z
  zone [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    ∀ z ∈ slit, Zone hall (y).X z.1 → (MixPlate.p v).H z = (TrayPlate.p v).H z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
