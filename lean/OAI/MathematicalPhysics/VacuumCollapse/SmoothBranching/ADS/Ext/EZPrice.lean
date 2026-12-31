module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Valuation arithmetic for the exterior iterations

`ezprice` combines the features of `eprice` (in `MenuPrice`) and
`zprice` (in `Base.ZPrice`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

open ZoomCalc

public section

/-- Like `zprice`, with `eprice` settings for arithmetic including menus. -/
scoped elab &"ezprice" a:ZPrice.args : tactic => ZPrice.evalWith menuPriceOptions a

open Desk in
example [Request] [Design] [Forecast] [Zoom] [Desk] [Compact]
    (u v : K) (hu : Price (-(menu 0).v 239 * xw 0) u)
    (hv : Price (fw 0) v) : High (xw 0) (u*v) := by
  ezprice [hu, hv]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
