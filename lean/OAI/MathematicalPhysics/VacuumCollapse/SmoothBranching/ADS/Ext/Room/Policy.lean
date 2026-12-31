module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Cases in the room

Vocabulary for ADS `rell`, `rattach`. These are variants of the ordinary
packet solver used,

* in the preparatory stationary work of year zero,
* when renewing stationarily through W,
* in short sweeps for upper and lower renewal.

Each case describes a selection of cells in one or two specified
years, affecting geometry too (e.g., whether to use geometry for the
lower side). Usually we work in pairs of broader and sharper cases,
the sharper (or "crisp") ones having fewer layers and sharper
widths of analyticity. We will use that the effective field in a
broader case can, in the right region, be computed to very high
accuracy by the corresponding crisp one.

Layer ranks are (0 to 9 inclusive) L, O, H, C, A, Arch, B, M, W, P.
Here are the cases with rank shorthand. Everything omits lip cells.
Use all the slots for the selected ranks according to geometry policy
(there is a trimming even *within* ranks when working on the lower side).

* Year-zero stationary preparation before pole:
  `dawn` through W. `crisp` BMW.
* Pole: `pole` through P. `ice` BMWP.
* Renewal (one or two years) with geometry for the lower side:
  * Stationary: `slate` C-W. `white` W (only needed for the first renewal).
  * Short lower sweep: `low` C-P. `sharp` WP.
* Renewal (one or two years) with geometry for the upper side:
  * Short upper sweeps, using just crisp solvers. `wide` BW. `high` BMWP.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

inductive Case
  | dawn | crisp | pole | ice | slate | white | wide | high | low | sharp
deriving DecidableEq

namespace Case

def crisp? : Case → Bool
  | crisp | ice | white | wide | high | sharp => true
  | _ => false

/-- In stationary preparation for year zero. -/
def morning : Case → Bool
  | dawn | crisp | pole | ice => true
  | _ => false

/-- For the short upper sweeps. -/
def upper : Case → Bool
  | wide | high => true
  | _ => false

/-- With geometry for the lower side. -/
def lower (k : Case) : Bool := !(k.morning || k.upper)

/-- Rank selection. -/
def hasRank (k : Case) (j : Year.Rank) : Bool :=
  match k with
  | dawn => j ≤ 8
  | crisp => 6 ≤ j && j ≤ 8
  | pole => j ≤ 9
  | ice => 6 ≤ j && j ≤ 9
  | slate => 3 ≤ j && j ≤ 8
  | white => j == 8
  | wide => j == 6 || j == 8
  | high => 6 ≤ j && j ≤ 9
  | low => 3 ≤ j && j ≤ 9
  | sharp => 8 ≤ j && j ≤ 9

/-! ## Tolls -/

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom] (k : Case) (y : Slip)

def charge : ℝ :=
  match k with
  | dawn | crisp => y.x * c 71
  | pole | ice => y.x * c 85
  | slate | white => if y.age = 0 then y.x * c 74.5 else y.old * c 77.2
  | _ => y.year.charge

def toll : Toll :=
  let t := if k.crisp? then Toll.zero y.year else Toll.base y.year
  { t with charge := k.charge y }

def u : ℝ := if k.crisp? then 0 else y.year.uThin

end Case

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
