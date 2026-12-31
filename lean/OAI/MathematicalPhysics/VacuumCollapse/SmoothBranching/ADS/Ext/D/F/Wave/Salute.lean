module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Cashbox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Docket

/-!
# A wave sweep license with clearing guarantee

In `Docket`'s setting, given admissible data from the preceding fan step, get

* the supply of packet solvers with all guarantees in `Wave.License`, and
* a promise to clear and issue the exit data upon achieving the target earnings.

The actual steering to meet the target can therefore be done separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Spool
open scoped Matrix FastAdd

section
variable [Request] [Design] [Forecast] [Zoom]

open Stage Silo J.Trainer

open J J.Ride Pict

/-- The final wind as seen at the junction. -/
structure Passage (b : House) (w : Wind b.active) : Prop where
  voucher : ∃ l, (pass b.toPurse).Voucher b.h.ann b.z.dial.a id w l
  anchor (X : K4) : b.h.level X ∈ Set.Icc b.goal (bay b.toPurse) →
    Price ((param b.toPurse).fy ((param b.toPurse).v 231.94)) (w.g 0 X - b.ga X)

/-- Clearing the waves given sufficiently high earnings. The earnings
can have been attained on *any* layout with any glider book. -/
structure Grant (b : House) (u : Fan.Ash b.active) (L : Supply b) : Prop where
  issue {f : Gateway} {q j} :
    Compatible b u f → f.Won → q.OK (op b f) → j.Funded →
    (L f q).Earn j (42 * b.u) →
    ∃ w, Daybreak b u f w ∧ ∀ θ, Passage b (w θ)

end

open Stage Silo J.Trainer
variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [Lease]

class Salute : Prop where
  begin [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {u : Fan.Ash house.active} :
    Equipped house u → ∃ L, License house u L ∧ Grant house u L

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave
