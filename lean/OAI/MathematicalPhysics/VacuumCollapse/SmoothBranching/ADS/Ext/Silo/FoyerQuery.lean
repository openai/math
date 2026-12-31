module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerCall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Inputs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw

/-!
# Queries to the static solver

`Bundle`: a family of calls, with one spectator parameter. Criteria:

* Select geometry in an available combination of years and surveys (see
  the tables).
* `Ready`: present a suitable bed metric and coat, including nominal accuracy
  tests for *active* parts of the plan.
* `Form`: use actual annual plans, allowing specialization in the spectator.

`Quote`: results, including

* basic controls on the effective fields,
* symmetry,
* a seal (abstract here) for further guarantees — access to internals
  of the WKB expansion; and invoices for comparing across solutions.

Pricing uses two years (possibly equal). The first year sets depth, the second
is for comparisons. The same solution may have several quotes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Crown Rotate

variable [Request] [Design] [Forecast]

section
variable [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

variable [Zoom]

structure Bundle extends Call where
  l : K → Relay.Ledger K
  l' : K → Relay.Ledger K
  Λ : K
  coat : K → Coat K KC
  g : K → Cloth K

namespace Bundle
variable (b : Bundle)

abbrev card (v : K) := b.toCall.card b.Λ (b.l v) (b.l' v) (b.coat v)

abbrev bed (v : K) := Call.tint (b.g v)

abbrev E (v : K) := b.toCall.E b.Λ (b.l v) (b.l' v) (b.coat v) (b.g v)
abbrev H (v : K) := b.toCall.H b.Λ (b.l v) (b.l' v) (b.coat v) (b.g v)
abbrev Hre (v : K) : Plate.FullFn K := fun p => (b.H v p).re

abbrev prize (v : K) := b.toCall.prize b.Λ (b.l v) (b.l' v) (b.coat v) (b.g v)

abbrev staff := Pen.Print.staff b.t.slip.page

abbrev tiled (i : Year.Cell) := (b.t.stave (b.l 0) b.q i).tiled

/-- Input width. The worse option is only for plans omitting main-year pens. -/
def limit (y : Year) (half : Bool) : ℝ :=
  if half then y.x * c 160 else y.B0

structure Ready (half : Bool) : Prop where
  slow : b.slow ⊆ cells b.t.hall.lane b.q
  fast : b.fast ⊆ cells b.t'.hall.lane .lite
  empty : half → b.slow = ∅
  lambda : Price 0 b.Λ
  healthy (v x) : Healthy (b.g v x)
  width : UniformZ (limit b.year half) (Function.uncurry b.g)
  coat (i) (hi : i ∈ b.slow) :
    Coat.Ready b.staff b.year (b.tiled i) (fun v => b.coat v i)
  now (h : b.slow.Nonempty) (v x) : Price b.year.tol (b.g v x - (b.l v).nom x)
  ahead (h : b.fast.Nonempty) (v x) : Price b.t'.slip.year.tol (b.g v x - (b.l' v).nom x)
  warm (h : b.guest) (v) : D.G.Warm b.t.hall b.t.slip (b.bed v)

structure Form (ν : K → K) (B B' : Brochure) : Prop where
  simple : ν = id ∨ ∃ v, ν = fun _ => v
  ticket : b.t = B.toTicket
  ticket' : b.t' = B'.toTicket
  ledger (v) : b.l v = B.ledger (ν v)
  ledger' (v) : b.l' v = B'.ledger (ν v)

abbrev meter (z : Year) : Counter.Meter :=
  ⟨⟨b.year, z⟩, Toll.base b.year, b.year.uThin, false⟩

abbrev rateWorld (Λ : K) (z : Year) : Score.World where
  Λ := Λ
  Ω := Plate.fullBand
  w := z.x * c 191
  r := z.reserve
  e := z.cap
  gain := z.spin

abbrev world (z : Year) := rateWorld b.Λ z

/-- Output analytic width. Crucially depends only on the *first*
year (even with both stands occupied). -/
abbrev width (y : Year) : ℝ := y.x * c 164

/-- Basic price throughout. -/
abbrev wage (z : Year) : ℝ := z.x * z.menu.v 214

/-! ## Symmetry test -/

structure Move (ν : K → K) (e : Spacing K) (v v' t θ : K) : Prop where
  round : Round e.inherited e.slow (ν v' - ν v) t
  az : IntK (b.t.hall.mz * θ / (2 * K.pi))
  bed : NomMatch (.az t θ) Set.univ (b.g v) (b.g v')
  coat (i) (hi : i ∈ b.slow) :
    Coat.Moves b.staff (b.coat v i) (b.coat v' i) (Iso.az t θ).pos

open scoped Matrix

structure Sync (v v' : K) (i : Iso) : Prop where
  density (x) : b.E v' (i.pos x) = i.mat (b.E v x)
  ham (x p) : ExactPrice 0 p → b.H v' (i.pos x, i.m *ᵥ p) = b.H v (x,p)
  graph (x ξ) : ExactPrice 0 ξ →
    (b.prize v').graph (i.pos x, Fin.tail (i.m *ᵥ Fin.cons 0 ξ)) = (b.prize v).graph (x,ξ)

end Bundle
end

/-- One-ticket renderer, such as for a checkpoint. -/
class Foyer.Projector [Block] where
  render (Λ : ℝ) (p : Relay.Print) (l : Relay.Ledger ℝ)
    (coat : Coat ℝ ℂ) (g : Cloth ℝ) : Prize ℝ ℂ

/-- Key for detailed WKB dossier. -/
class Foyer.Seal [Block] where
  good [Zoom] : Bundle → (K → K) → Spacing K → Year → Prop

variable [Block]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

abbrev OneRender [Foyer.Projector] := Foyer.Projector.render

namespace Bundle
variable [Foyer.Seal] [Zoom]

/-- Basic guarantees, plus a seal enabling further applications. -/
structure Quote (b : Bundle) (ν : K → K) (e : Spacing K) (z : Year) : Prop where
  meter : (b.meter z).OK
  world : (b.world z).OK
  wide : UniformZ (width b.year) (Function.uncurry b.E)
  bare (v x) : Price (wage z) (b.E v x - Raw.E b.Λ (b.bed v) x)
  film : Prize.Film (width b.year) (wage z) b.g b.Hre
  real_E (v x i j) : star (b.E v x i j) = b.E v x i j
  real_H (v x p) : ExactPrice 0 p → star (b.H v (x,p)) = b.H v (x,p)
  euler (v x p) (a : K) : ExactPrice 0 p → High 0 (a - 1) →
    b.H v (x, a • p) = (a : KC)^2 * b.H v (x,p)
  sync {v v' t θ} : b.Move ν e v v' t θ → b.Sync v v' (.az t θ)
  sealed : Foyer.Seal.good b ν e z

end Bundle

variable [Foyer.Seal]

/-- One-call rendering at any snapshot, given linked operands. -/
class Foyer.Display [Foyer.Projector] : Prop where
  link [Zoom] {b : Bundle} {ν e z} (q : b.Quote ν e z) (one : b.toCall = .one b.t)
      (v : K) (Λ : Hy ℝ) (l : Hy (Relay.Ledger ℝ)) (c : Hy (Coat ℝ ℂ))
      (g : Hy (Cloth ℝ))
      (lambda : Reads b.Λ Λ)
      (lobby : (b.t.lobby (b.l v) .full).Link (cells b.t.hall.lane .full)
        (lobbyRaw b.t.print l .full))
      (coat : ∀ i ∈ cells b.t.hall.lane .full, (b.coat v i).Renders (c i))
      (bed : Models (b.g v) g) :
    (b.prize v).Link (OneRender Λ b.t.print l c g)

/-! ## Availability in compact steps -/

/-- Single-ticket offers, full survey. -/
structure Foyer.Annual [Zoom] (B : Brochure) (e : Spacing K) (z : Year) : Prop where
  long {b : Bundle} {ν} : b.Form ν B B → b.q = .full → b.fast = ∅ →
    b.Ready false → b.Quote ν e z
  short {b : Bundle} {ν} : b.Form ν B B → b.q = .full → b.fast = ∅ →
    b.Ready false → b.guest = false → b.Quote ν e B.slip.year

open Ext.Stage Crown.Stage
variable [Aperture] [Vista] [Bell] [T.Glide.Early]
variable [AlmanacTables] [Script] [RSky.Lamp] [Cast]

/-- Current ticket only. Includes `Call.one` and `Call.plain`. -/
class OneTable [NomNow] : Prop where
  annual [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    letI := Scenario.calendar
    Foyer.Annual current (Calendar.slip 0).time (Calendar.slip 1).year

/-- Two tickets, looking ahead with the lite survey. Includes `Call.two`
and `Call.half`. -/
class TwoTable [NomNow] [NomNext] : Prop where
  duo [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {b : Bundle} {ν half} :
    letI := Scenario.calendar
    b.Form ν current ahead → b.q = .full → b.Ready half →
    b.Quote ν (Calendar.slip 0).time (Calendar.slip 1).year

/-- Next ticket only. For `lite`, no guest. -/
class NextTable [NomNext] : Prop where
  annual [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    letI := Scenario.calendar
    Foyer.Annual ahead (Calendar.slip 0).time (Calendar.slip 2).year
  lite [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {b : Bundle} {ν} :
    letI := Scenario.calendar
    b.Form ν ahead ahead → b.q = .lite → b.fast = ∅ → b.Ready false → b.guest = false →
    b.Quote ν (Calendar.slip 0).time (Calendar.slip 2).year ∧
    b.Quote ν (Calendar.slip 0).time (Calendar.slip 1).year

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
