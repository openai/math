module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair

/-!
# Egress after depth improvement

Here we have improved effective accuracy towards the lowest depths
required next year. Wages in the year-wide scenario (before dealing
with raw encoding of the outgoing state).

Among other properties, we have left distant parts of the last solution
of this year's passes unchanged.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]
local notation "z" => Calendar.slip 1

class Canopy [NomNext] [Plate.Rules] [LastBed] [LastPlate]
    [OutBed] [OutPlate] [OutCoat] : Prop where
  tucked [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Bowl.TuckHere
  plate [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.Handover Plate.Rules.island Plate.day1 hall y z (LastPlate.p 0) OutPlate.p
  gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Warden.Gross ((z).x * c 75) hall (z).time venue (5 - (y).X⁻¹) (fun _ => OutBed.g)
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (x) :
    Price ((z).x * (z).page.v 225) (OutBed.g x - LastBed.g 0 x)
  warm [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (x) :
    hall.level x ≤ 1000000 * ((z).X ^ 10)⁻¹ →
    Price ((z).f * (z).page.v 228) (OutBed.g x - repairK hall.ann venue x)
  far [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (x) :
    Bowl.Far hall x → OutBed.g x = LastBed.g 0 x
  phase [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∀ r ∈ Plate.slit, Bowl.Far hall r.1 → OutPlate.p.S r = (LastPlate.p 0).S r
  graph [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∀ r ∈ Plate.slit, Bowl.Far hall r.1 → OutPlate.p.H r = (LastPlate.p 0).H r

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
