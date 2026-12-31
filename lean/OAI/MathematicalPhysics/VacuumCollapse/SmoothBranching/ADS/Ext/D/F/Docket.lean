module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Pict.House
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Material
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DFareBirth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.GeoScallopsVisor

/-!
# Scripting emission

The setting and endpoint of ADS demit. See `F.Material` for the
entrance payload, `F.Pict.House` for plan conventions, `D.Purse`
for the conditions maintained during a ride.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide

/-- Index step for the carrier menu. -/
def copay [Request] [Design] [Forecast] [Zoom] (y : Slip) (b : Ann K) (mz : K) : K :=
  (ZoomCalc.mon (-(y.f * dgamma y.page)) / (mz * b.cu b.pdag)).floor + 1

abbrev inlet [Request] [Design] [Forecast] [Zoom] (r : Purse) : K :=
  1e-14 * r.z.dial.Ldiam

open Stage Silo J.Trainer

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [Lease]

def house [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Pict.House where
  toPurse := Clip.purse
  ga X := (Lease.now X).map (↑)
  goal := 0.8 * J.Ride.xJ Clip.purse (Scenario.spot 0).pJ
  G := copay Clip.purse.y Clip.purse.h.ann Clip.purse.h.mz
  net :=
    let y := Clip.purse.y
    Classical.epsilon (Visor y.nextDial Clip.purse.h.ann 505 (y.f / y.page.v 244.8))

class Docket : Prop where
  lawful [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : house.Lawful
  placed [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (Scenario.spot 0).Placed house.c.b house.c.m house.c.f
  healthy [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {X} :
    |house.h.level X| ≤ 3 * house.z.dial.Ldiam → Healthy (house.h.ann.gCart X)
  lamPocket_price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Price 0 (house.h.ann.pocketUnit^2 * house.h.lam)

variable [Plate.Rules]

/-- Run emission. Arrive set up for the ride at the junction.
There's one new birth, and we didn't change the field outside the
region indicated. -/
class Fire : Prop where
  emit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {w p} :
    let r := Clip.purse
    Material r Lease.now w p →
    (∀ χ, r.Storm (inlet r) 0.65 30 .entered (w χ)) →
    r.Lee (inlet r) 0.65 (r.width 75) (w 0) p →
    r.Axis r.wall p →
    ∃ w' p', J.Ride.Admission r (Scenario.spot 0).pJ Lease.now w' p' ∧
      r.Dent Plate.Rules.island Plate.day1 r.wall (J.Ride.bay r) p p' ∧
      ∀ X, r.h.level X ∉ Set.Icc (-0.5*r.z.dial.Ldiam) (0.05*r.z.dial.Ldiam) →
        w'.g 0 X = (w 0).g 0 X

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
