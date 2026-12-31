module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveCore

/-!
# Geometry tolls for ordinary pens

In contracting analytic kernels (ADS `breact`), there are several
different kinds of width budgets, in particular:

* spend for each transport (even if you iterate the same kind);
* spend another little for each new palette (color; *not* every transport);
* pay once up front for the geometry.

This record declares the budgets against which we can test the staves.
The same schedule is to apply across the different packet stages of a
solution, which may involve reuse of geometry from other solutions at
different budgets.

As elsewhere, widths in the zoom field are given by valuation thresholds
on perturbations. Larger numbers allow worse analyticity (smaller discs).

## Orientation

* A solution might involve pens of two consecutive scales (`y` then `z`).
  Or just a single scale.
* Each ordinary pen is calibrated for its own scale, e.g. tile pitch uses
  the width shelves for that scale.
* The schedule of tolls itself is based on just the slower scale `y`
  (the mileage). This deals also with effects such as the number of times
  one can incur a conditioning fee.
* `Toll.base y` gives generic rates; one can also use cheaper geometry,
  or have especially good widths or conditioning (even zero valuation
  cost in the case of `fee`).

This file just fixes numbers and data; arithmetic for the whole solution
will be covered separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

/-- A common schedule for widths. -/
structure Toll where
  /-- Geometry width. -/
  charge : ℝ
  /-- Conditioning allowance, normally tied to mileage. -/
  η : ℝ
  /-- Warp cost and basic offset width. Also bandwidth increment per
  color for edge scales. -/
  fee : ℝ
  /-- Max bandwidth in offset. -/
  cap : ℝ

variable [Request] [Design] [Forecast]

abbrev Year.charge (y : Year) : ℝ := y.x * c 99
abbrev Year.uThin (y : Year) : ℝ := y.x / y.menu.v 244.7
abbrev Year.uRich (y : Year) : ℝ := y.x / y.menu.v 244.55
abbrev Year.uCap (y : Year) : ℝ := y.x / y.menu.v 244.4

namespace Toll

/-- Generic toll. -/
def base (y : Year) : Toll := ⟨y.charge, y.η, y.η, y.uCap⟩

/-- Specialty sharp rate. -/
def zero (y : Year) : Toll := ⟨y.charge, y.η, 0, 0⟩

/-- Conditions for a solution at the mileage of `y`, with input
programs of offset width `u`. -/
structure Valid (t : Toll) (y : Year) (u : ℝ) : Prop where
  charge_min : y.uCap ≤ t.charge
  charge_max : t.charge ≤ y.charge
  η : t.η = y.η
  fee_nonneg : 0 ≤ t.fee
  fee_max : t.fee ≤ t.η
  cap : t.cap ≤ t.charge
  start : t.fee * c 72 ≤ u
  finish : u + t.fee * y.menu.v 242 ≤ t.cap

variable (t : Toll)

/-- Bandwidth for edge probes. -/
abbrev wide : ℝ := t.fee * c 60

/-- Edge bandwidths for next-year pens. -/
def hFast (a : Year.Cell) : ℝ := t.fee * (a.index + 1 : ℝ)

/-- Budget between the years. -/
abbrev hGuest : ℝ := t.fee * c 52

/-- Edge bandwidths for current-year pens. -/
def hSlow (a : Year.Cell) : ℝ := t.hGuest + t.hFast a

/-- Geometry budgets for pen `a`, calibrated to year `z` (which may differ
from the constructor's mileage). -/
def gear [Zoom] (z : Year) (p : Leaflet K) (a : Year.Cell) (port : K) (tiled : Bool) :
    Stave.Gear where
  tiled := tiled
  port := port
  ratio := p.ratio a
  b := t.charge
  η := t.η
  cost := t.fee
  offset := t.fee
  cap := t.cap
  pitch := z.pen a 20000
  stitch := z.pen a 45000

end Toll

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
