module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.CampaignErasePolicy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Radios
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.FoyerQuery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire

/-!
# Coming into the chamber

The layers, allowances and contracts for **erasure** around
the entrance to the chamber (after the peeled half solution,
for use in the transition and joins).

Compare ADS. For example, the
argument there that one can drop an expensive wave when
evaluating on a fixed metric, with causality continuing to work
just locally in the paid-for region. Here that idea works for *two*
metrics with a given price of local agreement. Our prices and
organization of the joins differ; see `Policy` for this stage's
erasure table. Horizontal exchange happens before observations
and hence does not require an assumption of agreement of two
actual graph targets in any prior region. It is available on the
effective Hamiltonians themselves. Similarly for the densities,
without small-residual requirements on the two inputs.

Vertical solves on the two different bills need not even be by
the same solver, and we're comparing across the ordinary and
special chamber passes. This makes an *absolute* comparison
(despite many differences) possible down near the chamber floor,
or up to fees much higher than just the H-fee (T_H up to margins),
as needed for the join arguments. One can also carry a special
occupant between passes by abstract receipt credentials even as
its wave changes, notably into an axial pass.

* `D.Campaign.Part`: vertical entrance fee. Estimates on a rolled-over
  prize, preparatory offers on trial metrics.
* `D.Campaign.Lease`: erasure contracts horizontally, among the five
  chair models. Plus divergence recovery. Contracts `main_...` support
  separate erasure/activation campaigns above this level.

These apply inside one compact step (years y and z); "main" as in
`Radios.main`, not a restriction on lane. The file is at actual year
parameters and may be used by later campaigns without any details of
the erasure or migration proofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace E.Engine
open ZoomCalc

/-- View oracle calls on their full domain as a layer. -/
def Oracle.layer [Zoom] (o : Oracle) (l : Load) (a : Air) : Raw.Layer :=
  fun g F H => o.Ready l a g ∧ F = o.serve l a g ∧ H = o.light l a g

end E.Engine
end

namespace Campaign

open ZoomCalc Silo Stage E.Engine T.Glide
open Raw

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [T.Glide.Early] [AlmanacTables] [Script] [Cast] [RSky.Lamp]
variable [NomNow] [NomNext] [MixBed]
variable [Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [E.Size] [G.Maker]
variable [G.Office] [Radios]

local notation "y" => nowTicket.slip
local notation "z" => nextTicket.slip
local notation "a" => Scenario.hall
local notation "o" => Radios.main

section Part

variable [LastBed] [LastPlate]

namespace Erase

/-! ## Entrance -/

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-- Cost envelope for the cheap trials into a half-session. -/
structure Cheap (g : K → Cloth K) : Prop where
  symm (v x) : (g v x).IsSymm
  width : UniformZ ((y).x * c 160) (Function.uncurry g)
  price (v x) : Price ((y).year.cheap 0 / 3) (g v x - MixBed.g v x)

/-- A metric qualified at a snapshot for a full ordinary session. -/
structure Primer (v : K) (g : Cloth K) : Prop where
  symm (x) : (g x).IsSymm
  width : UniformZ (z).year.B0 g
  price (x) : Price (z).year.tol (g x - NomNext.g v x)

/-- Bundle of sessions with ahead (lite) cells plus one guest. -/
abbrev half (g : K → Cloth K) : Bundle where
  toCall := .half nowTicket nextTicket
  l := current.ledger
  l' := ahead.ledger
  Λ := (a).lam
  coat := 0
  g := g

/-- Full cells with no guest; constant bundle (snapshot at v). -/
abbrev blank (v : K) (g : Cloth K) : Bundle where
  toCall := .plain nextTicket
  l _ := ahead.ledger v
  l' _ := ahead.ledger v
  Λ := (a).lam
  coat := 0
  g _ := g

/-! ## Rollover earnings -/

abbrev dividend := half LastBed.g

def threshold : Set K4 :=
  {x | Fuzzy (1.68e-6 * (z).dial.W) ((a).level x) ∧
    Fuzzy ((a).level x) (2 * (z).dial.Hdiam)}

def reservation : Set K4 :=
  {x | Fuzzy (1.68e-6 * (z).dial.W) ((a).level x) ∧
    Fuzzy ((a).level x) (2.5 * (z).dial.Hdiam) ∧
    ¬(z).dial.Admit (a).ann 980 x}

/-- Fit, and reservation of exact bed and phase information,
on the peeled half-session handed to this chamber. -/
structure Earnings : Prop where
  currency : Plate.Currency ((y).x * c 160) a y LastPlate.p
  axial (v) : ∀ u ∈ Plate.slit, (a).R u.1 ≤ Plate.seam (z).X →
    ¬Plate.Zone a (y).X u.1 → Plate.AxialAt (LastPlate.p v).H u
  paid (v) : ∀ u ∈ Plate.band,
    Fuzzy |(a).level u.1| (2.5 * (z).dial.Hdiam) →
    Price ((y).year.cheap 0 / 2) ((LastPlate.p v).S u)
  same (v) : ∀ x ∈ reservation, LastBed.g v x = MixBed.g v x
  zero (v) : ∀ u ∈ Plate.slit, u.1 ∈ reservation → (LastPlate.p v).S u = 0
  high (v) : ∀ x ∈ threshold,
    (dividend.prize v).Fits a ((a).eta + 1 / (y).X) (10 * (z).year.P 2) (LastPlate.p v) x
  clear (v) : ∀ x ∈ threshold,
    ¬(z).dial.Admit (a).ann 390 x →
    (dividend.prize v).Fits a ((a).eta + 1 / (y).X) (10 * (z).year.P 31) (LastPlate.p v) x
  away (v) (j : Year.Rank) (x) :
    Fuzzy (50 * (z).dial.W) ((a).level x) →
    (a).Scan (z).X (-0.03) x →
    ahead.through ((j.val : ℤ) - 1) v x ≤ 0.98 →
    (dividend.prize v).Fits a ((a).coneWidth (z).X (-0.03))
      ((z).year.output j) (LastPlate.p v) x

end Erase

open Erase

class Part [Foyer.Seal] : Prop where
  mix [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cheap MixBed.g
  last [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cheap LastBed.g
  close [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {g} :
    Cheap g → ∀ v x, Price ((z).x * (z).page.v 225) (g v x - NomNext.g v x)
  half_award [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {g} :
    Cheap g → (half g).Quote id (y).time (z).year
  blank_award [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {v g} :
    Primer v g → (blank v g).Quote (fun _ => v) (y).time (z).year
  earn [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Earnings

namespace Erase.Cheap
export Campaign.Part (mix last close)
alias award := Part.half_award
end Erase.Cheap

namespace Erase.Primer
alias award := Part.blank_award
end Erase.Primer

end Part

namespace Erase

open Score

variable [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]

/-! ## Idle guest ticket

Parameters for entering as an idle guest, independently of any particular
axial law. The ticket can be minted after the axial solver is in place.
It certifies the movement of a receipt (including migration from the
half-session guest), together with an actual peel.
-/

abbrev eras (v : K) : Air := fun i => if i = 2 then v else 0

abbrev desk (Ω : Avg.Port) : World := cashbox (a).lam (z).year Ω

abbrev till (f : Fee) : World := (desk (o).Ω).changeE (f.amount (z).year)

abbrev berth := 2.15 * ((y).f * db (y).page)

abbrev spine (v : K) := (o).layer .full (eras v)

abbrev cushion := (y).f * (y).page.v 233.46

/-- Scope for recovery estimates in the warm patch. -/
structure Wedge (U : Set K4) : Prop where
  low {x} : x ∈ U → Fuzzy (1e-19 * (z).dial.Ldiam) ((a).level x)
  high {x} : x ∈ U → Fuzzy ((a).level x) (1.94e-6 * (z).dial.W)
  spacious : Spacious (a).ann z U

/-- Global price on corrections to bare equations. -/
structure Bare (Ω : Avg.Port) (g F : MF) (H : OH) : Prop where
  vac : Price cushion (F - Raw.E (a).lam g)
  opt : PriceOn Ω cushion (H - Q g)

abbrev Keys := Fin (G.dim (y).page)
abbrev Token := Score.Receipt Keys

/-- Receipt for the guest in the half-sessions. -/
abbrev counter : Token := nowTicket.filmIssue.receipt 0 0

/-- Erasure rights for the receipt used in idle sessions.
Includes matching the earlier half-session guest at the wall,
where the chamber floor is no longer in view. -/
structure Voucher (r : Token) : Prop where
  scout : Scout Station.allowsIdle (a).ann (z).dial (a).lam (z).year (o).Ω berth r
  migrate : CanMigrate (a).ann (z).dial (a).lam (z).year Plate.fullBand berth r counter
  clean {U} : Wedge U → (till .ward).OK → r.Clean (till .ward) U

structure FareOK (r : Token) (v : K) (g F : MF) (H : OH) (Y : MP Keys) : Prop where
  voucher : Voucher r
  pass : ∃ B J, Raw.Pass (r.step (till .royal)) (fun _ => spine v) g F H Y B J
  bare : Bare (o).Ω g F H

/-- Including a reality condition for all metrics at which the earlier
layer was invoked. This lets us use real solver calls as auxiliaries. -/
def PaidFare (r : Token) (v : K) : Raw.Layer :=
  fun g F H => ∃ Y, FareOK r v g F H Y ∧
    ∀ t x i j, star ((g + freeze Y t) x i j) = (g + freeze Y t) x i j

/-! ## Lease -/

abbrev sideF (v : K) := Radios.setback (eras v)
abbrev sideH (v : K) := Radios.dawn (eras v)

abbrev sideLayer (v : K) : Raw.Layer :=
  fun g F H => (o).Ready .full (eras v) g ∧ F = sideF v g ∧ H = sideH v g

/-- Enrollment. The index `r` is inert except for idle sessions, where
it specifies a receipt, the same for both parties when comparing two
such sessions. When neither party is idle, can just use `counter`. -/
inductive Seat (r : Token) (v : K) : Chair → MF → MF → OH → Prop
  | main {g} : (o).Ready .full (eras v) g →
      Seat r v .main g ((o).serve .full (eras v) g) ((o).light .full (eras v) g)
  | side {g} : (o).Ready .full (eras v) g →
      Seat r v .side g (sideF v g) (sideH v g)
  | idle {g F H} : PaidFare r v g F H → Seat r v .idle g F H
  | paid {g} : Cheap g →
      Seat r v .paid (Call.tint (g v)) ((half g).E v) ((half g).H v)
  | plain {g} : Primer v g →
      Seat r v .plain (Call.tint g) ((blank v g).E v) ((blank v g).H v)

abbrev scope (m n : Chair) := shared (o).Ω Plate.fullBand m n

/-- Motion test for the earlier main packet geometry, with rotation. -/
def MainFence (b : Air) (U : Set K4) : Prop :=
  ∀ i ∈ Silo.cells (a).lane .full, i.rank.val < 3 → ¬Geo.isLip i →
    ∀ e, Scope.Fenced (((ahead.lobbyISO .full (.az (b 0) (b 1)) (b 2)).stave i).wing e) U

end Erase

open Erase

class Lease : Prop where
  /-- Comparison through a permitted region, at a permitted fee. -/
  compare [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {r v s U f m n g F H g' F' H' p} :
    Here (a).ann (z).dial s U → s.compat f m n →
    Seat r v m g F H → Seat r v n g' F' H' → PriceOn U p (g - g') →
    Gains (a).lam (z).year U (scope m n) (f.amount (z).year) p g F H g' F' H'
  /-- Flat comparison price specialized to all the cheap trials. -/
  high [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {g g'} :
    Cheap g → Cheap g' → ∀ v,
      PriceOn Plate.fullBand ((y).f * (y).page.v 234) ((half g).H v - (half g').H v)
  side_bare [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] {v g} :
    (o).Ready .full (eras v) g →
    Bare Plate.fullBand g (sideF v g) (sideH v g)
  side_rec [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) (f : Fee) {U} :
    Wedge U →
    (f = .royal → ∀ x ∈ U, ¬(z).dial.Admit (a).ann 390 x) →
    (sideLayer v).Rec U (f.amount (z).year) (z).year.spin
  idle_rec [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (r v) {U} :
    Wedge U →
    (PaidFare r v).Rec U (Fee.ward.amount (z).year) (z).year.spin
  main_rec [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (b) {U} :
    Avg.Wide ((z).x * c 90) U →
    (∀ x ∈ U, Fuzzy (1e-19 * (z).dial.Ldiam) ((a).level x)) →
    ((o).layer .full b).Rec U (Fee.ward.amount (z).year) (z).year.spin
  main_lip [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (b) {U} :
    Avg.Wide ((z).x * c 90) U → MainFence b U →
    let l := (o).layer .full b
    l.Lip l (a).lam U (z).year.cap (z).year.spin ∧
    l.Light l U ((o).Ω ∩ Prod.fst ⁻¹' U) Score.Q (z).year.cap (z).year.spin

namespace Erase.Cheap
export Lease (high)
end Erase.Cheap

end Campaign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D
