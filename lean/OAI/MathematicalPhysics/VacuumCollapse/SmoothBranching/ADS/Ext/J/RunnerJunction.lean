module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ride
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days

/-!
# Junction station

The junction step of ADS `dstations`. Cross the junction and advance
both the vacuum solution and the comparison plate.

In addition to `Ride.Advance` there's the claim about a new badge in
the plate. All changes are shallow enough that this change can happen
*after* earlier plate edits.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ext.Stage Silo Stage.Scenario D
open Trainer
open D.Clip (purse)

variable [Request] [Design] [Forecast] [Block]
  [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
  [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
  [Script] [Cast] [NomNext]
  [Plate.Rules] [Anchor.Oracle] [Lease]

class Junction : Prop where
  advance [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {w P}
      (h : Ride.Admission purse (spot 0).pJ Lease.now w P) :
    ∃ w' P', Ride.Advance purse Lease.incoming w w' P' ∧
      purse.Dent Plate.Rules.island Plate.day1 (Ride.bay purse) (4 * Ride.front purse) P P'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
