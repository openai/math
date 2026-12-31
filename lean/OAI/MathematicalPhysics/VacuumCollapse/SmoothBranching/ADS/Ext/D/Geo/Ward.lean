module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsBank

/-!
# Issuing a year of short-chord geometry

Using the annual criterion `Fresh` for the bare geometry (ADS dann),
get the bank of calibrated wings, hence also (by `Scallops`)
their footprint laws.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false

public section

open ZoomCalc

class Ward [Request] [Design] [Forecast] [Widget] : Prop where
  bank [Zoom] {v : Vintage} (h : v.Fresh) : Nonempty v.Bank

namespace Vintage.Fresh
variable [Request] [Design] [Forecast] [Widget] [Ward] [Zoom] {v : Vintage}

theorem wiring (h : v.Fresh) : Nonempty (Wiring v) :=
  (Ward.bank h).map Vintage.Bank.toWiring

theorem swash [Scallops] (h : v.Fresh) : v.Swash :=
  (Ward.bank h).elim Scallops.swash

end Vintage.Fresh

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo
