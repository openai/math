module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PhaseKit

/-!
# Journey data for E (Paper III, §§RO,RE)

Two itineraries through the leading motion:

* On the long journey we run pricing and read the action of
  the apertures.
* On the short journey we run both planning and pricing.
  Prices of individual slow pulses here are *also* valid on
  wider arcs. This lets us use real approximation in the
  prescription.
* We have exact frame synchronization on a common suffix,
  even under suitable additional strokes. For transmitted
  stresses we'll have a small error from the different
  launch-to-gate segments.

This file is the input interface (see Wayfare for the plan's
construction); see Delivery for what we must produce.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise

open Pulse Material

variable [Scale]

/-- Data for one journey. -/
structure Journey where
  U : Set 𝓡
  start : 𝓡
  finish : 𝓡
  depth : 𝓡 → ℝ
  F : AsymptoticVector3 → Path
  /-- True for the tight widths needed for all (even fast strokes);
  false for extra widths needed for slow strokes. -/
  dial : Bool → MovingDomain.Clock
  /-- Spatial cap directions through this journey. -/
  cap : Set AsymptoticVector3

namespace Journey
variable (j : Journey)

def band (fast : Bool) := (j.dial fast).restrict j.U

abbrev width (fast : Bool) := (j.band fast).width

def dotF (x) := dirDerivWithin j.U 1 (j.F x)

/-- Axis for the circle tensor at depth. -/
def axis (x) (t) := j.F x t *ᵥ Polar.D x
def D (x) (t) := clen (j.axis x t)
def circle (x) (t) := j.D x t • Stroke.projector (j.axis x t)

variable [p : Params] [Farm]

abbrev W := yard 8

/-- Arc of fixed x and changing t, or the reverse. -/
structure Line where
  x : AsymptoticVector3
  t : 𝓡
  v : AsymptoticVector3
  w : 𝓡

namespace Line
variable (l : Line)

def X (z : 𝓡) := l.x + z • l.v
def T (z) := l.t + z * l.w

/-- Weight for variations. Seek a price that gains this factor
(relative to the estimate for size — not necessarily relative
to the true size; on temporal arcs we can have order-one changes). -/
def discount : ℝ := (pr (if l.w ≠ 0 then 326.3 else 400))⁻¹

end Line

structure ArcAt (fast : Bool) (l : Line) : Prop where
  space : l.x ∈ W
  time : l.t ∈ j.U
  kind : (l.w = 0 ∧ l.v ∈ j.cap) ∨ (l.v = 0 ∧ l.w ∈ j.width fast l.t)

/-- Prices on one of these arcs through the motion. -/
structure Base (l : Line) (d : ℝ) : Prop where
  F : Fare (fun z => Geo.bar d (j.F (l.X z) (l.T z))) (pr 300)
  dot : Fare (fun z => Geo.bar d (j.dotF (l.X z) (l.T z))) (pr 300)
  move : Fare (fun z => Geo.bar d (j.F (l.X z) (l.T z) - j.F l.x l.t)) l.discount
  circle : Fare (fun z => j.circle (l.X z) (l.T z)) (pr 300 / d)

/-- Through the journey. For integration, depth only decreases
from launch; decreases toward finish. -/
structure OK : Prop where
  start : j.start ∈ j.U
  finish : j.finish ∈ j.U
  ord : j.U.OrdConnected
  small : ∀ t ∈ j.U, ‖t‖ ≤ 1
  high : ∀ t ∈ j.U, 1 ≤ j.depth t
  early {t s} : t ∈ j.U → s ∈ uIcc j.start t → j.depth t ≤ j.depth s
  late {t s} : t ∈ j.U → s ∈ uIcc j.finish t → j.depth s ≤ j.depth t
  band (k) : (j.band k).OK
  span : ∀ t ∈ j.U, (j.band false).span t ≤ (pr 326.5)⁻¹
  tight : ∀ t ∈ j.U, (j.band true).span t ≤ (j.band false).span t / pr 327
  base (l) : j.ArcAt false l → j.Base l (j.depth l.t)
  F : RegularOn (fun q => j.F q.1 q.2) (W ×ˢ j.U)
  det : ∀ x ∈ W, ∀ t ∈ j.U, (j.F x t).det = 1

end Journey

open Journey

variable [p : Params]

def grid : Lattice := ⟨E.meshInv, E.ε, E.α⟩

theorem grid_good : grid.Good where
  integer := E.meshInv_int
  pos := E.meshInv_pos
  mesh := E.norm_meshInv
  shift := ((norm_inv _).trans (congrArg Inv.inv (norm_cpowN _))).le
  tilt := (norm_inv _).trans (congrArg Inv.inv (norm_cpowN _))
  tilt_pos := inv_pos.mpr (cpowN_pos _)

/-- Long-journey spatial arcs. -/
def lanes : Set AsymptoticVector3 :=
  ball 406.2 ∩ {v | ‖v 2‖ < (pr 422)⁻¹}

/-- Journeys and pulse books.

* There are two books: slow and fast (the Bool flag means fast).
* `rpm`: quotients of the book's stroke rates by the garden
  weight (i.e. rates before multiplication by the weight).
* In addition, all terminal pulse weights are multiplied by
  (garden weight × taper)² for their actual use.
* `fixedBill`: static pulse weights, before this multiplier.
  These are zero on the fast book; they're required to be
  positive on atoms with a tilt.
-/
class Plan where
  long : Journey
  short : Journey
  common : Set 𝓡
  gate : 𝓡
  book : Bool → Book
  taper : Bool → AsymptoticVector3 → 𝓡
  rpm : Bool → Fin 4 → Weights
  fixedBill : Bool → Weights

export Plan (long short common gate book taper rpm fixedBill)

variable [Plan] [Farm]

abbrev gardenA := Farm.garden.a

/-- Axial spin coefficient. -/
abbrev spin := Farm.garden.b

def multiplier (fast : Bool) (x) := (taper fast x * gardenA x) ^ 2

/-- Response to the weights. The plan reads this on
the short journey; later we'll have to deliver it on
the long one. -/
def response (fast : Bool) (w : Weights) (x) (t) :=
  multiplier fast x •
    (book fast).response grid w x (E.frame x) short.start (short.F x) t

def comparison : ClockAgreement.Comparison :=
  ⟨long.U, long.start, short.U, short.start, common, pr 403 ^ 3, pr 402⟩

def land (s : Set AsymptoticVector3) : MovingDomain.Sheet AsymptoticVector3 := ⟨W, fun _ => s⟩

/-- Crossing the gate on either journey. Also: for the
fast clock stroke, the product of temporal arc width
with the physical size of the curl increment is at most
1 up to arbitrarily small standard losses. -/
structure Crosses (j : Journey) : Prop where
  start : j.start ≤ gate
  common : common ⊆ j.U
  stable {t s} : t ∈ Reserve.common → (j.band false).same t s → s ∈ Reserve.common
  deep : ∀ t ∈ j.U, t ≤ gate → pr 403 ≤ j.depth t
  clock : ∀ i ∈ (book true).tags, ∀ x ∈ Journey.W,
    ∀ t ∈ j.U, ∀ w ∈ j.width true t,
    let inc := w * ((book true).get i).rate 3 x
    ‖inc‖ ≤ pr 308 ∧
    ∀ c : ℝ, 1 < c → j.D x t * |inc| ≤ fixed c

/-- Conditions on the plan. Of note:

* Frame agreement, in the stroke-stable form
  `ClockAgreement.Agreement`.
* Axial spin for the long journey; tilted pulses only
  after exactly clearing the spin.
-/
class Planned : Prop where
  zone : Journey.W ⊆ Polar.zone
  garden : MovingDomain.LineExtensionBound (land (ball 405)) gardenA 1
  yard {x} : gardenA x ≠ 0 → x ∈ yard 6.01
  long_ok : long.OK
  short_ok : short.OK
  lanes_eq : long.cap = lanes
  ball_eq : short.cap = ball 406.2
  long_cross : Crosses long
  short_cross : Crosses short
  common_ord : common.OrdConnected
  gate_mem : gate ∈ common
  suffix : ∀ t ∈ long.U, gate ≤ t → t ∈ common
  depth : EqOn long.depth short.depth common
  width (k) : EqOn (long.width k) (short.width k) common
  sync : ∀ x ∈ Journey.W, ClockAgreement.Agreement comparison 128 (spin x • Polar.D x)
    (long.F x) (short.F x)
  wedge : ∀ x ∈ Journey.W, ClockAgreement.HasSpin long.U (spin x • Polar.D x)
    (long.F x) (long.dotF x)
  valid (k) : (book k).Valid grid W
  taper_price (k) : MovingDomain.LineExtensionBound (land (ball 405)) (taper k) 1
  rate_price (k h) : Paid (land (ball 405)) (book k) (rpm k h)
    (pr (if k then 328.1 else 325.1))
  rates (k h) : ∀ i ∈ (book k).tags, ∀ x ∈ Journey.W,
    ((book k).get i).rate h x = gardenA x * rpm k h i x
  clears (k) : ∀ i ∈ (book k).tags, ((book k).get i).tilt ≠ 0 →
    ∀ x ∈ Journey.W, spin x + ∑ h, ((book k).get i).rate h x = 0
  fast : ∀ i ∈ (book true).tags,
    ∀ h : Fin 4, h ≠ 3 → ((book true).get i).rate h = 0
  paid (k) : Paid (land (ball 406)) (book k) (fixedBill k) (pr 365.5)
  positive (k) : ∀ i ∈ (book k).tags, ((book k).get i).tilt ≠ 0 →
    ∀ x ∈ Journey.W, 0 < fixedBill k i x ∧ (pr 365.5)⁻¹ ≤ ‖fixedBill k i x‖
  blank : fixedBill true = 0

/-- Additional (variable) pulse order. -/
structure Allows (k : Bool) (w : Weights) : Prop where
  paid : Paid (land tips) (book k) w (pr 365.5)
  relative : ∀ i ∈ (book k).tags, ((book k).get i).tilt ≠ 0 →
    ∀ x ∈ Journey.W, ‖w i x‖ ≤ pr 311.15 * ‖fixedBill k i x‖

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
