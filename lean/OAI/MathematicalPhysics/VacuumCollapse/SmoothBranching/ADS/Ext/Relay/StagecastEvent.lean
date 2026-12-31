module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.StagecastCurrency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterToll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight

/-!
# Running the relay

When we call on the relay construction for one or two years,
these are our basic criteria. This covers the calls at a step
with actual nominations, and also e.g. simulations with
extensions. Compare the prices for years and tolls, and the
basic bounds for nomination (`Taut`). ADS especially dann,
rgeo and rattach.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

/-! ## Persistent environment -/

/-- Main parameters not varying. -/
structure Province [Zoom] where
  venue : Cloth K
  hall : Hall K

/-- For geometry to impose its requirements on these parameters. -/
class Rider [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] where
  admits [AlmanacTables] [Zoom] [Desk] [Calendar] : Province → Prop

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]

structure Province.OK [Rider] [AlmanacTables] [Zoom] [Desk] [Calendar]
    (p : Province) : Prop where
  compact : Desk.Compact
  conditions : Conditions p.hall
  main : Calendar.lane = .main
  quiet : Calendar.dw = 1 → p.hall.d ^ s 630 * 1000 ≤ p.hall.ann.a * p.hall.ann.quiet
  admits : Rider.admits p

section
open Desk

def Province.dawn [T.Glide.Early] : Province where
  hall := dawnHallK
  venue := dawnVenueK

def Province.actual [AlmanacTables] [Script] [Zoom] [Desk] [Compact] [Scenario] :
    Province where
  hall := Scenario.hall
  venue := Scenario.venue

/-- Main lane, at dawn. -/
class DawnCordial [Rider] [T.Glide.Early] : Prop where
  ok :
    letI := Dawn.desk .main
    letI := Dawn.calendar .main
    letI := AlmanacTables.dummy
    Province.dawn.OK

/-- Main lane, at a step. -/
class Cordial [Rider] [AlmanacTables] [Script] : Prop where
  ok [Zoom] [Desk] [Compact] [Scenario] :
    letI := Scenario.calendar
    Scenario.lane = .main → Province.actual.OK

end

/-! ## Calling on the relay -/

variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Basic requirements. Offset `i`, width fee `w`. -/
structure Event (p : Province) (i : ℤ) (b : Brochure) (w : ℝ) : Prop where
  edition : Edition i b.toTicket p.venue
  hall : b.hall = p.hall
  index : i = 0 ∨ i = 1
  taut : Taut w p.hall p.venue b.nom
  nonneg : 0 ≤ w
  width : w ≤ b.slip.x * c 95
  near : Warden.Near p.hall b.slip.oldX b.nom
  wide : b.slip.age = 0 → ∀ v x, |p.hall.level x| ≤ p.hall.d ^ s 630 / 100 →
    b.nom v x = p.hall.ann.gCart x
  fair : Grazing.Fair Calendar.dw p.hall.d p.hall.m Calendar.slow
    (fun v => (b.ledger v).graze)

/-- In a call the zoomed data matches. -/
theorem Event.card {p : Province} {i : ℤ} {b : Brochure} {w : ℝ}
    (h : Event p i b w) :
    shadowCard b.print = ⟨p.hall, b.slip.toAlmanac, p.venue⟩ := by
  rw [← h.hall]
  refine shadowCard_eq h.edition.link ?_ h.edition.date h.edition.models
  exact (congrArg Hall.ann h.edition.hall).symm

/-- In consecutive years. -/
structure Change (y z : Brochure) : Prop where
  graze : y.slip.age ≠ 0 → ∀ v, (y.ledger v).graze = (z.ledger v).graze
  price : ∀ v x, Price (y.slip.x * y.slip.page.v 221) (y.nom v x - z.nom v x)
  width : UniformZ (y.slip.x * c 99) (Function.uncurry z.nom)

/-- A single year. -/
structure Stagebill where
  i : ℤ
  b : Brochure
  w : ℝ

abbrev Stagebill.OK (s : Stagebill) (p : Province) : Prop := Event p s.i s.b s.w

/-- One or two years. -/
structure Ensemble where
  y : Stagebill
  z : Stagebill
  pair : Bool

def Ensemble.day (e : Ensemble) (b : Bool) : Stagebill :=
  if b then e.z else e.y

structure Ensemble.OK (e : Ensemble) (p : Province) : Prop where
  y : e.y.OK p
  z : e.z.OK p
  solo : (!e.pair) → e.y = e.z
  pair : e.pair → e.y.i = 0 ∧ e.z.i = 1 ∧ Change e.y.b e.z.b

theorem Ensemble.OK.day {e : Ensemble} {p : Province} (h : e.OK p) :
    ∀ b, (e.day b).OK p
  | false => h.y
  | true => h.z

def Stagebill.solo (s : Stagebill) : Ensemble := ⟨s, s, false⟩

theorem Stagebill.OK.solo {s : Stagebill} {p : Province} (h : s.OK p) :
    s.solo.OK p :=
  ⟨h, h, fun _ => rfl, fun h => Bool.noConfusion h⟩

def Ensemble.coupon (e : Ensemble) : Coupon :=
  ⟨e.y.b, e.z.b, e.pair, Calendar.dw⟩

def Stagebill.coupon (s : Stagebill) : Coupon := s.solo.coupon

/-! ## Widths for geometry -/

def rimFee (crop : Crop) (y : Slip) : ℝ :=
  match crop with
  | .full => y.x * c 25
  | .lite => y.old * c 65
  | .lower => 0

/-- Conditions on the toll for this use of the geometry.
Note that the toll may be set at the rate of an earlier year. -/
structure Roomy (t : Toll) (i : ℤ) (y : Slip) (w : ℝ)
    (crop : Crop) (r : Year.Rank) : Prop where
  charge : 10^100 * (Calendar.dw * s 650 + w + y.fee.finer + y.x / y.page.v 243)
    ≤ t.charge
  rim : r ≤ 4 → 10^100 * rimFee crop y ≤ t.charge
  pole : r = 9 → 10^100 * y.fee.pole ≤ t.charge
  rate : ∃ o, (o = 0 ∨ o = i) ∧ t.charge ≤ (Calendar.slip o).year.charge ∧
    ({ Toll.base (Calendar.slip o).year with charge := t.charge } = t ∨
     (6 ≤ r ∧ { Toll.zero (Calendar.slip o).year with charge := t.charge } = t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
