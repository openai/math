module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.FolioCross

/-!
# An active ledger for waxing

This concerns geometry used as input to an effective-field solve in the
annual deep extension (waxing). The extra regularity obtained in the
drive through the station uses **preservation** of tight pocket widths
by the WKB *program operations* in place of intermediate width estimates
that might be entirely too lossy. The ledger implements this. Compared
with a renewal, things we have to handle here include

* trial leading metrics in the accuracy run, not just incoming meters of
  regularity;
* in the Exit setting, inherited programs.

`Active`: the climate (extra regularity preserved ledger), access for
the trial metrics, and redemption of the extra regularity at solve's end.
Actual geometry funding using this ledger will also involve sector tests
against it, and in Exit also an extension of an incoming ledger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Crown Counter

variable [Request] [Design] [Forecast] [Zoom] [Block] [Relay.Press] [T.Disk.Engine]
  [Geo.Widget] [Relay.Head] [E.Size] [G.Office] (e : Era)

structure Active (P : Ledger) : Prop where
  climate : e.orbit.Climate P
  entry : Orbit.Entry P e.nom
  skin {g} : e.Skin g → ∀ i j, P (tick 1) (fun _ z => Orbit.pose (g - e.nom) z.1 z.2 i j)
  temp {E H} : e.orbit.Calm P e.J E H → e.Warm e.J (fun v x => (E v x).map KC.re)
  warmExit : e.pb = false → e.Warm (e.win e.u (3 * e.u)) e.g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
