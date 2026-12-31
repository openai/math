module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Saga
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Material

/-!
# At the departure from the axial chamber

Between years we splice a gauge in the chamber and solve there,
earning orders up to those required for the stations work. In
particular we reach the global optical plate *before* station
emission, including a presentation by rays on the apron.

See ADS chamber to emission transition; D.Campaign.Join.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false

public section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Relay.Press] [T.Disk.Engine]
  [Aperture] [Vista] [Bell] [AlmanacTables] [Geo.Widget] [Relay.Head]
  [RSky.Lamp] [Pen.Press] [Pen.Chief] [Relay.Loom] [E.Size] [G.Maker]
  [Script] [Cast] [NomNext] [LastBed] [LastPlate] [J.Anchor.Oracle] [J.Trainer.Lease]

class Pressed : Prop where
  offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    ∃ w p, Saga.Offer w p ∧ F.Material Clip.purse J.Trainer.Lease.now w p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
