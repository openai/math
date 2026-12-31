module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Eye.Weld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days

/-!
# Welding, forge and probe contracts in the compact step
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open D Ext.Stage Silo

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

/-- Pilot energy calculations on the cabinet. -/
class Eye.EnergyTheory : Prop where
  flight [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {t c w} :
    Clip.purse.Ready t c w →
    Eye.Flight Clip.purse w c (Clip.cabinet true).look.back
      (fun a z => ((Clip.cabinet true).look.H1 (w.take (c.project a)) z).re)

/-- Forge availability in the plate's nominative annulus geometry. -/
class Eye.ForgeTheory [Ray.Rule] [Plate.Rules] : Prop where
  forge [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Eye.Forge Clip.purse Plate.Rules.island Plate.day1

/-- Install the junction marker, optical precision through the door.
See `Eye.Requests` and `Eye.Weld`. -/
class EyeTheory [Plate.Rules] : Prop where
  weld [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Eye.Weld Clip.purse Plate.Rules.island Plate.day1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
