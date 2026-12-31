module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutReelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver.Buffer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutTapesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeWorld
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeDirect
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SixthChannelsStation

/-!
# Resolver estimates through plots

Definitions for the clipping and coupling argument. The basic estimate
uses an observer (offset chart, lab chart or aligned variables), a plot
cost, space-time costs (allowing anisotropic), and one budget; there
is also a squarefree mask on plot derivatives after the ribbon stage.

Use near the splice of depth ~ P^(-0.4):
* `Fresh` covers splice to macro, d ≳ P^(-0.45)
* `Deep` covers splice to axis, d ≲ P^(-0.39)

The field is outer plus pulse spliced there; we budget
`d^density` tails on both sides, d the depth. The law response is
split in three: a slow part with tail `d^(nTail−1)` (outer-side expansion),
pulse output, and high-order error. We retain this split after recording
the fields and law responses through mixed derivatives. On the first
axis we can compare the slow part with a target and gain.

Depth powers here matter since derivatives cost roughly 1/d
through cases of interest. We keep slow tail expansions also in
comoving coordinates, at the same cap as in uncut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price
open ER Wedge Packet Filter Topology Function
open scoped Accelerate
set_option synthInstance.maxSize 512

/-! ## Shared premises -/

section
open ER.Inp

abbrev Track := X 2 × X 4
abbrev Ramp := (X 2 × ℝ) × X 4

/-- Common inputs to the Canvas proof (also use `Buffer` and
`Ladder`). Results from uncut, ribbons, births, virtual stages;
station, wedge geometry and pricing facts. -/
class Basis [Epoch] : Prop where
  align : Tack
  wind : Winding.Winder
  uncut_ : ∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → UncutBook k
  tape_ : ∀ k : ℋ Knob, Ev (‖k‖ ≤ 1) → TapeBook k
  wedge : Wedges
  access : ∃ r : ℝ, 0 < r ∧ Ev (∀ a ∈ levels, ∀ x ∈ readPatch, ∀ z, Nearby z →
      Metric.closedBall x r ⊆ Source.chart z ''
        (((drum a).wedge ∩ (drum a).punct) \ (drum a).cove (20 * rimTail)))
  good : Source.Good cfg rates
  rate : rates.κ = κ
  roster_ : Roster
  shelf_ : Shelf
  lanes_ : Lanes
  kiln_ : Kiln
  blaze_ : Blaze
  coal : Coal.SupplyKit
  matched : Recomposer
  patch : StationFIR
  lin : LinCTail
  traces {n : ℕ} {r : Reel n} : r.Full → Ev (album.SoundAt r.tubes r.p) → r.Traces
  stripes : Ev (∀ t θ, stripe t θ ∈ Set.Icc (waist 0.98) (waist 0.80))
  degreeF : ∃ n, TaylorCost Track localF n ∧ (n : ℝ) < Epoch.big 1000
  degreeD : ∃ n, TaylorCost Track (fderiv ℝ localF) n ∧ (n : ℝ) < Epoch.big 1000
  rampF : ∃ n, TaylorCost Ramp localF n ∧ (n : ℝ) < Epoch.big 1000
  rampC : ∃ n, TaylorCost Ramp localC n ∧ (n : ℝ) < Epoch.big 1000

end

variable [Epoch]

/-! ## Observation windows -/

abbrev Pic (E : Type) := X 2 → X 4 → E
abbrev Event := X 4

def pull {E : Type} (f : Pic E) (A : Pic Event) : Pic E :=
  fun q => f q ∘ A q

def Like {E : Type} (f g : ℋ (Pic E)) (x : ℋ Event) : Prop :=
  Ev (uncurry f =ᶠ[𝓝 (0, x)] uncurry g)

def Aims (A : ℋ (Pic Event)) (x y : ℋ Event) : Prop :=
  Ev (Tendsto (uncurry A) (𝓝 (0, x)) (𝓝 y))

abbrev PM := Mask (Fin 2)

/-- Local observation window. Plot center is 0; `read q` maps to the
coordinates of the field being tested. -/
structure Glass where
  mask : PM
  pc : ℋ (X 2)
  cap : ℋ (X 4)
  x : ℋ Event
  read : ℋ (Pic Event)

namespace Glass

def Targets (g : Glass) (x : ℋ Event) := Aims g.read g.x x

def through (g : Glass) (A : ℋ (Pic Event)) : Glass :=
  { g with read := pull A g.read }

def cost (g : Glass) : ℋ (Fin 2 ⊕ Fin 4 → ℝ) :=
  Sum.elim g.pc g.cap

end Glass

/-- Direct window. -/
def port (mask : PM) (pc : ℋ (X 2)) (x : ℋ Event) (cap : ℋ (X 4)) : Glass :=
  ⟨mask, pc, cap, x, fun _ => id⟩

/-- Direct window, uniform event cost. -/
def flat (mask : PM) (pc : ℋ (X 2)) (x : ℋ Event) (cap : ℋ ℝ) : Glass :=
  port mask pc x fun _ => cap

/-- Comoving window. -/
def box (mask : PM) (pc : ℋ (X 2)) (x : ℋ Event) (cap : ℋ (X 4)) : Glass :=
  ⟨mask, pc, cap, ocean.boxPt x, fun _ => ocean.boxMap x⟩

def Seen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Glass) (f : ℋ (Pic E)) (w : ℋ ℝ) : Prop :=
  K.g.Sym ⊤ (uncurry (pull f g.read)) (0, g.x) g.cost w g.mask.left

/-- Change observation. -/
def Zoom (g h : Glass) :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace ℝ E]
    ⦃f : ℋ (Pic E)⦄ ⦃w : ℋ ℝ⦄, Seen g f w → Seen h f w

abbrev Joint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (Pic E)) (x : ℋ Event) : Prop :=
  UCAt ⊤ (uncurry f) (0, x)

/-! ## The main fields

For a paired plot the fields are Eulerian, except for quantities
of law response with a tail expansion (`cert`, `raw`, `bill`), and
their rebased versions.
-/

abbrev Film := X 2 → TenF

namespace Strokes

variable [Cur] (s : Strokes)

def chartP : Pic Event := fun q => (s.atQ q).draft.chart
def backP : Pic Event := fun q => (s.atQ q).draft.back

/-- Transition: tuned aligned to varying aligned coordinates. -/
def move : Pic Event := fun q => s.backP q ∘ chart

def beam (i : BID) : Film := fun q => (s.atQ q).beam i
def old (i : BID) : Film := fun q => (s.atQ q).old i

def host : Film := fun q => (s.atQ q).host
def law (q : X 2) := (s.atQ q).law

def cert : Film := fun q => (s.atQ q).cert

def raw : Film := fun q => (s.law q).F (s.host q) ∘ s.chartP q

def lin (f : Film) : Film :=
  fun q => (s.law q).base.linF (s.regular q) (f q)

/-- Aligned fields before bump. -/
def rem : Film := fun q => (s.atQ q).draft.trim.rem
def part : Film := fun q => (s.atQ q).draft.trimPart (s.atQ q).rawB
def base : Film := fun q => (s.atQ q).draft.trim.host
def bump : Film := fun q => (s.atQ q).bump

/-- The old noncusp tail (Eulerian). -/
def dust : Film := pull (s.rem - s.part) s.backP

/-- Plot versions of total burst and forecast acceleration.
`s.spark q` via `Coal` is definitionally the single-slice formula
`(s.atQ q).spark`: total fire in Eulerian coordinates. -/
def spark := Coal.burst s.coal
def flare := Coal.flare s.coal

def cool := Coal.burst (fun i => (s.coal i).cool)

variable (Q : Bobbin)

def waves : Film := fun q => (s.shuttle q).waves (Q q)
def outer : Film := fun q => (s.atQ q).outer (Q q)

def noise : Film := fun q => (s.shuttle q).noise (Q q) ∘ s.chartP q

/-- The law expanded on fresh shells, with negligible errors. -/
def bill := s.raw + s.noise Q

/-- Full law response; recording it gives `Strokes.acc`. -/
def answer (g : TenF) : Film :=
  fun q => (s.law q).F (s.clip Q q + g)

def clipCool : Film := fun q => splice (s.regular q) (s.outer Q q) (s.cool q)

/-- Renormalize and compose back to *fixed* aligned coordinates. -/
def rebase (f : Film) : Film :=
  fun q => (f q - f 0) ∘ s.move q

def core := s.rebase s.cert
def skin := s.rebase (s.bill Q)

def rebates (v : List (Fin 2)) :=
  mince (Coal.record v (s.skin Q)) (Coal.record v s.core)

/-- First field for drop analysis. Agrees on the wedge with the
derivative of `clipCool`, and globally is the field minus an
explicit direct packet displacement. -/
def spare : TenF :=
  s.h Q [0] - fun x => Splice.chip x •
    (Coal.record [0] s.spark x - Coal.record [0] s.cool x)

end Strokes

/-- Return from fixed aligned coordinates to the lab. -/
def restore [Cur] (f : Film) : Film := fun q => f q ∘ chartInv

/-! ## Some costs

* The two spatial prices of interest are the slow cap `m.cap`
  and the wheel price ~constant/d.
* In comoving coordinates we use the slow *shell* cap `m.slow.cap x`
  and a few other space/time pairs of costs.
* Plot PC: `Winding.cost` for host input (or arbitrary PC in a Bond),
  `Winding.pc` for ribbon. Final `pricePC`, with a P^100 allowance
  (e.g. for changing coordinates in the plot).
-/

def density : ℝ := Source.m rates

def pricePC (γ t : ℋ ℝ) : ℋ (X 2) := fun _ => rate γ (100*p) t

/-- Large-cost observation in lab coordinates. -/
def bench (γ : ℋ ℝ) (x : ℋ Event) :=
  flat .simple (pricePC γ (x 0)) (chart x) (wheelCost x)

/-- Comoving observation in fixed alignment, at final PC.
`H^6` is at least any directional shell cost in the slow caps. -/
def seat (γ : ℋ ℝ) (x : ℋ Event) (T : ℋ ℝ) :=
  (box .simple (pricePC γ (x 0)) x (X.cons T fun _ => H.val^6)).through (fun _ => chart)

/-- Rounded-down tail exponent used in the last splice. -/
@[price_unfold] def slope : ℝ := root - (20 : ℝ)

@[price_unfold] def tail (x : ℋ Event) : ℋ ℝ := wheel x ^ slope

/-- Error unit, usually `r` negative hundreds. -/
@[price_unfold] def err (x : ℋ Event) (r : ℝ) : ℋ ℝ :=
  pay (r*theta) * wheel x ^ highN

/-- Through the level 95 drum. -/
abbrev On (x : ℋ Event) := Ev (x ∈ (drum 95).wedge)

/-- Tiny. Below all slots. Here we use 1.08 rather than the 1.1 in Shade. -/
abbrev Tiny (x : ℋ Event) := K.Bd (-1.08*p) (Splice.size x)

abbrev Tipped (x : ℋ Event) :=
  Ev (ocean.ρ x ≤ H.val ^ (-Fourth.Drop.Tip.L'))

/-! ## Coupling with uncut
-/

/-- Premise for slow bounds to be used near an observation time.
Only slow packets then in season need be considered. -/
structure Bond (m : Mode) (pc : ℋ Pay) (s : ℋ Strokes) (τ : ℋ ℝ) : Prop where
  rig : Rigged m pc s
  put {i : ℋ BID} : Born i → Ev (slowID i = true) →
    ∀ {t : ℋ ℝ}, ordinary.Dom (t-τ) 1 → Ev (t ∈ (birth i).season) →
    ∀ j, Stitch.Put (birth i).parcel ((s j).sent i) (pc t j)

/-- Regular-tail estimates for outer-side forcing. Aligned coordinates. -/
structure Stamp (m : Mode) (M : PM) (pc : ℋ (X 2)) (w : ℋ ℝ)
    (f B : ℋ Film) (x : ℋ Event) : Prop where
  regular : Zoned x → Seen (flat M pc x m.cap) B w
  warm : Bay x → Seen (flat M pc x m.cap) f w
  cold : Mid x → Fresh x →
    Seen (box M pc x (m.slow.cap x)) (f-B) (w * ocean.ρ x ^ (nTail-1))
  lower : Below x → Fresh x → Like f B x

/-- Budget used for `raw`. Slight polynomial costs in slow cap are OK. -/
@[price_unfold] def wool : ℋ ℝ := H.val ^ (0.001 : ℝ)

/-! ## Shape and charging -/

/-- Eulerian bounds at a point of the level 100 drum. -/
structure Figure (γ : ℋ ℝ) (f B : ℋ Film) (x : ℋ Event) : Prop where
  warm : Far x → Seen (bench γ x) f 1
  cold : Mid x → Seen (bench γ x) (f-B) (tail x)
  lower : Below x → Like f B (chart x)
  tiny : Tiny x → Like f B (chart x)

/-- Cooler cap far down a shell. -/
structure Chill (m : Mode) (γ : ℋ ℝ) (f B : ℋ Film) (x : ℋ Event) : Prop
    extends Figure γ f B x where
  tipped : Mid x → Tipped x → Seen (seat γ x m.cap) (f-B) (tail x)

/-- Plot words used in recording. -/
structure Reads (γ : ℋ ℝ) (v : List (Fin 2)) : Prop where
  once : v ∈ Mask.simple
  wage : v.length = 1 ∨ Ev (γ = 0)

/-- Gap hypothesis for charging at `chart x`. -/
structure Harmless (g : ℋ TenF) (x : ℋ Event) : Prop where
  here : Evap ⊤ g (chart x)
  patch (y : ℋ Event) : Ev (y ∈ readPatch) → Evap ⊤ g y

/-- Compact temporal limit. -/
def SafeValue (g : ℋ (Ten ℝ)) : Prop :=
  ∃ a, Cv g a ∧ Temporal (unpack a)

/-! ## Birth sums -/

open Classical in
def lamps [Cur] (x : Event) : Finset BID :=
  (watch (x 0)).filter fun i => Coal.LitUp i (chart x)

def slowLamps [Cur] (x : Event) : Finset BID :=
  (lamps x).filter fun i => slowID i

def ribbons [Cur] (x : Event) : Finset BID :=
  (lamps x).filter fun i => !slowID i

abbrev LitHere (x : ℋ Event) (i : ℋ BID) :=
  Ev (i ∈ lamps x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Resolver
