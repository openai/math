module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront

/-!
# Annular footprint bounds on a ticket

What is needed for coverage and movement exclusions in full
surveys. `View` includes earnings through a footprint even if the
`through` union incorporates some non-D footprints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc T.Glide Silo Stage

variable [Request] [Design] [Forecast] [Block] [Zoom]
  [Relay.Press] [Relay.Loom] [T.Disk.Engine] [Geo.Widget]

structure View (t : Brochure) : Prop where
  weather : Weather t.hall.ann t.slip
  profile (i) (hi : i ∈ cells t.hall.lane .full) (v e) :
    Profile t.hall.ann t.slip.dial i ((t.stave .full i v).wing e)
  through (k : Geo.Row) (present : k.Present t.hall.ann)
      {j : ℤ} (hj : k.tier ≤ j) {X}
      (lo : -0.64 * t.slip.dial.Ldiam ≤ t.hall.level X)
      (hi : t.hall.level X ≤ 0.99 * k.diam t.slip.dial)
      (ap : t.slip.dial.Admit t.hall.ann (k.rung + 12) X) (v) :
    9 ≤ t.through j v X

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope
