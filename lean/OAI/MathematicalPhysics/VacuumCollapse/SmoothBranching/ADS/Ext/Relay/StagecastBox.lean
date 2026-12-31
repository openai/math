module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Open
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Crossing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Ordering geometry at the relay

The goal here is to license the solving with any of the
packets of the relay (seven layers), and admit short chords as well.
Including mixing two years (interaction in one direction).
We use the criteria in `Binder.Passport`; this file is for stating
the part supplied by the relay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast]

/-- Part of a year to use. -/
structure Lot where
  survey : Survey
  short : Bool
  cells : Finset Year.Cell

abbrev Lot.outer (l : Lot) := Passport.outer l.cells

/-- A condition on all layers used in the relay. -/
def Lot.All (l : Lot) (q : Year.Rank → Prop) : Prop :=
  ∀ a ∈ l.outer, q a.rank

variable [Block] [Press] [Bell]
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- These cells are in stock, and we paid for their widths. -/
structure Lot.Paid (l : Lot) (s : Stagebill) (t : Toll) : Prop where
  cells : l.outer ⊆ Press.cells l.survey.crop
  roomy : l.All (Roomy t s.i s.b.slip s.w l.survey.crop)

/-- Which years and which parts. -/
structure Order where
  e : Ensemble
  y : Lot
  z : Lot
  toll : Toll

namespace Order

def single (s : Stagebill) (l : Lot) (t : Toll) : Order :=
  ⟨s.solo, l, l, t⟩

variable (o : Order)

def lot (d : Bool) := if d then o.z else o.y

/-- Charge at (possibly discounted) rates for the first year. -/
def Rate (t : Toll) (y : Year) : Prop :=
  t.charge ≤ y.charge ∧
    ({ Toll.base y with charge := t.charge } = t ∨
     { Toll.zero y with charge := t.charge } = t)

structure Paid : Prop where
  paid (d) : (o.lot d).Paid (o.e.day d) o.toll
  solo : (!o.e.pair) → o.y = o.z
  pair : o.e.pair → o.y.short = false ∧
    (o.y.survey.crop = .lower ↔ o.z.survey.crop = .lower) ∧ o.y.survey.crop ≠ .lite
  rate : Rate o.toll o.e.y.b.slip.year

def OK [Aperture] [Vista] (p : Province) : Prop := o.e.OK p ∧ o.Paid

/-- Zone for short chords to occupy. -/
abbrev zone : Set K4 :=
  {x | |o.e.y.b.hall.ann.level x| ≤ 2 * o.e.y.b.slip.dial.Hdiam}

variable [Head] [D.Geo.Widget] [T.Disk.Engine]

abbrev folio (d : Bool) :=
  Passport.file (o.e.day d).b (o.lot d).survey (o.lot d).short

/-- Licenses for this order. Note both are acquired at the same zone. -/
structure Given (p : Province) (P : Tabs.Weather (Fin 3)) : Prop where
  outer (d) : Passport.Outer P o.toll (o.folio d) (o.lot d).cells
    p.hall.ann o.zone o.toll.η
  allow (d) : Passport.Allow P o.toll (o.folio d) (o.lot d).cells
    p.hall.ann o.zone o.toll.η
  after : o.e.pair → (o.folio false).After P o.toll o.y.outer (o.folio true) o.z.outer

end Order

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
