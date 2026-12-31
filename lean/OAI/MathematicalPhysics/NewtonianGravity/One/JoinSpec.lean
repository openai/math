module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.HalfSpec

/-!
# Counted flights: definitions and specification

Definitions for Paper I §J. From one full processor to an adjacent one;
here the count parameter `n` is a *half* count (from an end cut to the middle,
or from the middle to the other end cut). The flight may be specified from
either side. `Side.future` means specifying the departure endpoint;
`Side.past` means specifying the arrival endpoint (running the flight backwards).
The dynamics and unit conventions within the leg are given in physical-forward time,
in particular with a common definition of the winding (total count divided by L at departure).

The basic parameters at fixed count are

* a base point (`Seat`) on the given side, and
* a control `Key` (two coordinates and the final part of the opposite seat).

-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Three (Dim)
open scoped RealInnerProductSpace
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox
    OAI.MathematicalPhysics.NewtonianGravity.FastVolume OAI.MathematicalPhysics.NewtonianGravity.FastCoord

/-- The control at fixed seat. The real pair is an ellipse parameter, chosen here
as a departure-terminal label rather than a middle reading; it is common to
both sides. -/
abbrev Key (d : ℕ) := Spinor d × ℝ × ℝ

/-- Parameters of a flight from one end, at fixed count and joint levels. -/
abbrev Booking (D : Dim) := Seat D.p D.d × Key D.d

namespace Problem

/-- A leg and the choice of panel on each side. -/
@[ext]
structure Bridge (P : Problem) where
  d : P.Query
  p : Side → Panel P.D

namespace Bridge

variable {P : Problem}

local notation "C" => Seat P.D.p P.D.d
local notation "K" => Key P.D.d
local notation "T" => Ticket P.D.d

section

variable (b : P.Bridge)

/-- Query at the indicated end. -/
def q : Side → P.Query
  | .future => b.d
  | .past => b.d.next

/-- Panels were chosen at a common dither. -/
def Valid : Prop := ∃ ζ : ℝ, ∀ s, b.p s = (b.q s).panel ζ

/-- Total winding, in departure units. -/
def ωn (n : ℕ) : ℝ := 2 * n / b.d.L

variable (s : Side)

/-- Winding center at a seat, independent of choice of side. -/
def ωc (c : C) : ℝ := c.gr.zeta * b.d.ω

/-- The half flight at one end. -/
def half : P.Half s := ⟨b.q s, b.p s⟩

/-- Reference ticket. -/
def ticket : T := (b.half s).ticket

/-! ## Matching

For the matching equations we can vary the levels, in particular the angular one.
We take one fixed energy at both ends (with unit change),
leaving angular momentum among the conclusions of the matching.
-/

/-- Angular momentum and seat. -/
abbrev Base (D : Dim) := Biv D.d × Seat D.p D.d

/-- Parameters (base, control), at fixed count and energy. -/
abbrev Param (D : Dim) := Spread D (Key D.d)

/-- Unknowns: ticket on this side, (base, ticket) on opposite side. -/
abbrev Vars (D : Dim) := Ticket D.d × Spread D (Ticket D.d)

/-- Specify a control/key and a mismatch in middle coordinates. -/
abbrev Goal (D : Dim) := Key D.d × Middle D.Ext D.d

/-- Base center. -/
def base (P : Problem) (g : Gr P.D.d) : Base P.D := (0, Seat.center _ g)

/-- Reference unknowns. -/
def start (g : Gr P.D.d) : Vars P.D :=
  (b.ticket s, base P g, b.ticket s.flip)

/-- Ellipse readings off the first two coordinates of the departure ticket.
On actual flights these are prescribed via the key. -/
def mark (t : T) : ℝ × ℝ :=
  let v := t.2 - (b.ticket .future).2
  (⟪axis P.D.d 0, v⟫, ⟪axis P.D.d 1, v⟫)

/-- Key function on the unknowns. -/
def key (x : Vars P.D) : K :=
  (x.2.1.2.beta, b.mark (if s = .future then x.1 else x.2.2))

variable (n : ℕ)

/-- The key and mismatch.
The argument `e` gives energies in encounter units. -/
def constraint (e : Side → ℝ) (A : Base P.D) (x : Vars P.D) : Goal P.D :=
  (b.key s x, (b.half s.flip).middle n (e s.flip, x.2) -
    (b.half s).middle n (e s, A, x.1))

/-- The solve for a given key and zero mismatch, near the reference. -/
irreducible_def solve (e : Side → ℝ) (u : Param P.D) : Vars P.D :=
  rootNear (fun x => b.constraint s n e u.1 x - (u.2, 0))
    (b.start s u.1.2.gr)

/-! ## Actual levels -/

/-- Encounter-scaled energies. -/
def energy : Side → ℝ := fun j => (b.q j).e

def actual (c : C) (η : K) : Param P.D := (((b.q s).ang, c), η)

/-- Ticket used at the given end of an actual flight. -/
def ticketAt (c : C) (η : K) : T :=
  (b.solve s n b.energy (b.actual s c η)).1

/-- Actual transfer to the opposite end. -/
def across (c : C) (η : K) : C :=
  (b.solve s n b.energy (b.actual s c η)).2.1.2

/-- Arguments for the given half. -/
def args (x : Booking P.D) : Half.Args P.D :=
  ((b.q s).e, ((b.q s).ang, x.1), b.ticketAt s n x.1 x.2)

/-- Half-flight virtual coordinate at the supplied seat and ticket (on true levels). -/
def terminal (c : C) (t : T) : P.D.Z :=
  (b.half s).z ((b.q s).e, ((b.q s).ang, c), t)

/-- Virtual coordinate at the given end. -/
def z (c : C) (η : K) : P.D.Z :=
  b.terminal s c (b.ticketAt s n c η)

/-- Specify the same flight from the other end. -/
def flip (x : Booking P.D) : Booking P.D :=
  (b.across s n x.1 x.2, x.1.beta, x.2.2)

/-- Endpoint on the processor section. -/
def port (x : Booking P.D) : Tile P.D :=
  (x.1, b.z s n x.1 x.2)

/-- Absolute Jacobian of `z` in the control. -/
def D (c : C) (η : K) : ℝ :=
  jac (fderiv ℝ (b.z s n c) η)

/-- Physical flux density in these coordinates, conditioned by energy and angular
momentum. Panel held fixed; this has its intended meaning when the panel is the one
for this seat. -/
def rate (x : Booking P.D) : ℝ :=
  let q := b.q s
  (q.enc (b.p s)).density q.e q.ang x.1 * b.D s n x.1 x.2

/-! ## Straight comparison -/

/-- Angular momentum, seat in representative coordinates. -/
def repBase (c : C) : Base P.D :=
  (c.gr.resetAng ((b.q s).ang), c.rep)

/-- Energies in representative coordinates. -/
def repEnergy (c : C) : Side → ℝ := fun j => c.gr.resetEnergy (b.energy j)

def gain := (b.half s).gain

/-- Sticking site data, in common units. -/
def stuck (A : Base P.D) : Y P.D.Ext P.D.d :=
  Y.scale (b.gain s).1 (b.gain s).2 (makeY (b.q s).y A.2.xi A.2.gr A.1)

def guess (g : Gr P.D.d) := g.timeFactor * b.d.time

/-- Straight split velocity via duration solve (first component of `Leg.solve`),
common units. -/
def aim (e ω t : ℝ) (y : Y P.D.Ext P.D.d) : V P.D.d :=
  let f (l : Leg P.D.p) (z : Y P.D.Ext P.D.d) :=
    l.splitV P.sep (l.duration P.sep P.κ t z e ω) z
  match s with
  | .future => f b.d.leg y
  | .past => -f b.d.leg.reverse (Y.rev y)

/-- Straight comparison velocity (in the representative coordinates of this seat),
parameterized by real total winding. -/
def star (c : C) (ω : ℝ) : V P.D.d :=
  (b.gain s).2⁻¹ •
    b.aim s (b.repEnergy c .future) ω (b.guess c.rep.gr) (b.stuck s (b.repBase s c))

end

/-!
## Joining specification

Paper I §J. Here we document what survives from the construction of the joins,
for use downstream. This is a problem-level interface: see
`OAI.MathematicalPhysics.NewtonianGravity.One.World` for the filters. The estimate scale is
`b.d.a` and the shape width is `b.d.w` (even at the arrival end).

The data summarized here are at the true levels. On a bridge, the panel
is held fixed at each end. Thus the smoothness assertions and derivatives
are for one branch; the dispatch among branches as the dither varies is a
separate issue.
-/

open Filter NC

section

variable (b : P.Bridge) (s : Side) (n : ℕ)

/-- The reversed parameters give the same flight, and the changes of parameter
balance both fluxes exactly. -/
structure Exact (c : C) (η : K) : Prop where
  beta : (b.across s n c η).beta = η.1
  flip_flip : b.flip s.flip n (b.flip s n (c, η)) = (c, η)
  endpoint : (b.half s).endpoint n (b.args s n (c, η)) =
    (b.half s.flip).endpoint n (b.args s.flip n (b.flip s n (c, η)))
  port : DifferentiableAt ℝ (b.port s n) (c, η)
  flip : DifferentiableAt ℝ (b.flip s n) (c, η)
  D_cont : ContinuousAt (Function.uncurry (b.D s n)) (c, η)
  D_pos : 0 < b.D s n c η
  jac_port : jac (fderiv ℝ (b.port s n) (c, η)) = b.D s n c η
  flux : b.rate s n (c, η) =
    b.rate s.flip n (b.flip s n (c, η)) * jac (fderiv ℝ (b.flip s n) (c, η))

end

variable {α : Type} (l : Filter α) (b : α → P.Bridge)

local notation "A" => fun i => Query.a (d (b i))
local notation "W" => fun i => Query.w (d (b i))

structure Batch : Prop where
  query : Tendsto (fun i => (b i).d) l P.queries
  valid : ∀ᶠ i in l, (b i).Valid

/-- Seat range (works on either side). -/
structure Range (c : α → C) : Prop extends Batch l b where
  gr : ∀ᶠ i in l, dist (c i).gr (gb _) ≤ 0.01
  xi : ModLe l A (fun i => (c i).xi) W
  beta : ModLe l A (fun i => (c i).beta) W

/-- Count, seat and key in range. -/
structure Booked (n : α → ℕ) (c : α → C) (η : α → K) : Prop extends Range l b c where
  count : ModLe l A (fun i => (b i).ωn (n i) - (b i).ωc (c i)) W
  key : ModLe l A η W

/-- Information at the given seat (without specifying any count). -/
structure Stationed (s : Side) (c : α → C) : Prop where
  ticket : Moderate l A (fun i => (b i).ticket s)
  star : Tame 3 l A (fun i => (b i).ωc (c i)) (fun i => (b i).star s (c i))
  twist : ModUnit l A (fun i => ⟪axis P.D.d 0,
    fderiv ℝ ((b i).star s (c i)) ((b i).ωc (c i)) 1⟫)
  star_err : ModLe l A (fun i => (b i).star s (c i) ((b i).ωc (c i)) - ((b i).ticket s).1) W
  terminal : Tame 3 l A (fun i => (b i).ticket s) (fun i => (b i).terminal s (c i))
  iso : ModIso l A (fun i => fderiv ℝ ((b i).terminal s (c i)) ((b i).ticket s))

/-- Flight properties, including the important thin-scale comparison of actual and
straight split velocities on the key fiber. Also the Jacobian scale; this can only
be expected on true counted flights. -/
structure Flights (s : Side) (n : α → ℕ) (c : α → C) (η : α → K) : Prop where
  exact : ∀ᶠ i in l, (b i).Exact s (n i) (c i) (η i)
  ticket : Tame 2 l A η (fun i => (b i).ticketAt s (n i) (c i))
  ticket_err : ModLe l A
    (fun i => (b i).ticketAt s (n i) (c i) (η i) - (b i).ticket s) W
  velocity : Tame 2 l A η (fun i u =>
    ((b i).ticketAt s (n i) (c i) u).1 - (b i).star s (c i) ((b i).ωn (n i)))
    (fun i => (b i).d.L⁻¹)
  z : Tame 2 l A (fun i => (c i, η i)) (fun i x => (b i).z s (n i) x.1 x.2)
  D : ModBoth l A (fun i => (b i).D s (n i) (c i) (η i)) (fun i => (b i).d.L⁻¹ ^ P.D.d)
  D_rel : Tiny l A (fun i =>
    (b i).D s (n i) (c i) (η i) / (b i).D s (n i) (c i) 0 - 1)
  drift : ModLe l A (fun i => (b i).across s (n i) (c i) (η i) - c i) W
  flip : Tame 2 l A (fun i => (c i, η i)) (fun i => (b i).flip s (n i))

/-- Forward transfer of shapes and the Jacobian of reparameterization. -/
structure Transfer (n : α → ℕ) (c : α → C) (η : α → K) : Prop where
  shape : ModLt l A (fun i =>
    let ω := (b i).ωn (n i)
    let q := (b i).d
    q.fiberProj (((b i).across .future (n i) (c i) (η i)).1, ω) -
      q.M (q.fiberProj ((c i).1, ω))) W
  jac_flip : Tiny l A (fun i =>
    jac (fderiv ℝ ((b i).flip .future (n i)) (c i, η i)) - |(b i).d.M.det|)

variable (S : Late P.Outer α) (s : Side)

/-- Information known when doing the intrinsic computation from a seat.
In addition to access on both panels, we know the seat and levels after
undoing the seat's rotation and velocity similarity. -/
structure Known (c : α → C) : Prop where
  aware (j) : Aware S (fun i => (b i).q j) (fun i => (b i).p j)
  rep : Cheap S (fun i => (c i).rep)
  energy : Cheap S (fun i => (c i).gr.resetEnergy ((b i).q s).e)
  ang : Cheap S (fun i => (c i).gr.resetAng ((b i).q s).ang)

/-- Results accessible from such information. -/
structure Available (c : α → C) : Prop where
  ticket : Cheap S (fun i => (b i).ticket s)
  star {ω : α → ℝ} :
    Cheap S ω → ModLe S.l A (fun i => ω i - (b i).ωc (c i)) W →
    Cheap S (fun i => (b i).star s (c i) (ω i))
  terminal {t : α → T} :
    Cheap S t → Tiny S.l A (fun i => t i - (b i).ticket s) →
    Cheap S (fun i => (b i).terminal s (c i) (t i))
  z {n : α → ℕ} {η : α → K} :
    Booked S.l b n c η → Free S n → Cheap S η →
    Cheap S (fun i => (b i).z s (n i) (c i) (η i))

end Bridge

open Bridge

variable (P : Problem)

/-- Join specification at an arbitrary scenario. -/
structure GoodJoin : Prop where
  stationed {α : Type} {l : Filter α} {b : α → P.Bridge} {c} (s) :
    Range l b c → Stationed l b s c
  flights {α : Type} {l : Filter α} {b : α → P.Bridge} {n c η} (s) :
    Booked l b n c η → Flights l b s n c η
  transfer {α : Type} {l : Filter α} {b : α → P.Bridge} {n c η} :
    Booked l b n c η → Transfer l b n c η
  available {α : Type} {b : α → P.Bridge} {S : NC.Late P.Outer α} {s c} :
    Range S.l b c → Known b S s c → Available b S s c

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
