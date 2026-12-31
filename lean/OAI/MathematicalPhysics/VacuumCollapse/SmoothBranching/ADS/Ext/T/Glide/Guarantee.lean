module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlidePort
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spine.Flown
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot

/-!
# Annulus and placement guarantees to the exterior iteration

See `Port`. There are two parts to the interface here.

* `Early` and the contracts in its namespace. For the main lane,
  even before we have the schedule. In particular, the temporary
  depth origin anticipates the one in the iteration.
* `Safe`, `Positions`. For any step (and either lane), in the
  `Scenario` framework.

The relation is given by `Anticipation`. In particular in a scenario
at a standard index (hence not `Late`), the main annulus and placements
are precisely as anticipated, **in K**. Not all the raw data has to match:
we don't require the temporary depth origin in `Early` to be exactly
right as a real number.

There will be additional contracts. For instance, `Safe` doesn't
include the vacuum equation; see elsewhere for that condition on
the quiet band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block]

namespace Early

variable [Early]

abbrev annK : Ann K := Ann.shadow ann
abbrev spotK (i : ℤ) : Spot K := Spot.shadow (spot i)

/-- Geometric guarantee. -/
class Safe : Prop where
  regular : annK.Regular (s 582)
  flown : annK.toSpine.Flown (s 582)
  orient : annK.orient = -1
  link : annK.Link ann

/-- Placement guarantee. The price for `F` is read off from the growth
with fixed first menu. -/
class Positions : Prop where
  placed (n : ℕ) :
    (spotK n).Placed annK firstMenu (Lane.main.startWt * (firstMenu.ratio : ℝ) ^ (n+1))
  link (n : ℕ) : (spotK n).Link (spot n)

end Early

open Desk Stage.Scenario

variable [Script]

/-- A working width exponent for the annulus: tiny on the scale of `x`. -/
abbrev fee (x : ℝ) (m : Menu) : ℝ := x / (m.v 245 : ℝ) ^ 100

section

variable [Zoom] [Desk] [Desk.Compact] [Scenario]

/-- Geometric guarantee for the annulus available in a scenario. -/
structure Safely : Prop where
  regular (i : ℤ) (hi : Ev (0 ≤ here.i + i)) :
    ann.Regular (fee (xw i) (menu i))
  flown (i : ℤ) (hi : Ev (0 ≤ here.i + i)) :
    ann.toSpine.Flown (fee (xw i) (menu i))
  orient : ann.orient = if Scenario.lane = .main then -1 else 1
  link : ann.Link point.env.ann
  link0 : ¬ Late → ann.Link point.env.ann0
  shadow0 : ¬ Late → ann = Ann.shadow point.env.ann0

/-- Placements at offsets, including current and next. -/
structure Positioned : Prop where
  placed (i : ℤ) (hi : Ev (0 ≤ here.i + i)) :
    (spot i).Placed ann (menu i) (fw i)
  link (i : ℤ) (hi : Ev (0 ≤ here.i + i)) :
    (spot i).Link (point.env.spot (here.i + i))

/-- Consistency of early predictions in a scenario.
When using these facts, recall `Scenario.zoom`: in the case
`¬ Late` we can assume the block zoom. -/
structure Anticipated [Early] : Prop where
  ann_main : ¬ Late → Scenario.lane = .main → ann = Ann.shadow Early.ann
  spot_main : ¬ Late → Scenario.lane = .main →
    ∀ i : ℤ, 0 ≤ i → Ev (point.env.spot i = Early.spot i)
  ann0_main : ¬ Late → Scenario.lane = .main → Ev (point.env.ann0 = Early.ann)
  ann0_disk : Scenario.lane ≠ .main → Ev (point.env.ann0 = point.env.ann)

end

class Safe : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] : Safely

class Positions : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] : Positioned

class Anticipation [Early] : Prop where
  holds [Zoom] [Desk] [Desk.Compact] [Scenario] : Anticipated

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
