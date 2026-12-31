module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysWardDealer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareActual

/-!
# Hard rescue at a junction

Interface between the D annular construction and rescue (ADS).
The dealer is available in the low chamber, for junctions with
compatible ticketing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc D

open Silo Ext.Stage

attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext]

class WardRescue : Prop where
  fund [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {u : Bench Clip.purse}
      {G w j} {b : Book} {v : Speed b} :
    u.c.Ticket u.s G w j → u.c.LoaderTicket u.s → b.Valid u.s → v.Valid u.s u.s.lastBand →
    u.c.Dealer u.s v u.allow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
