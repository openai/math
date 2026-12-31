module

public import OAI.MathematicalPhysics.NewtonianGravity.One.Problem.Digital
public import OAI.MathematicalPhysics.NewtonianGravity.One.JoinSpec
public import OAI.MathematicalPhysics.NewtonianGravity.One.Processor.Codec

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 3

namespace OAI.MathematicalPhysics.NewtonianGravity.One
open Filter Set MeasureTheory
open scoped ENNReal FastNormed FastBox FastVolume

/-- Fixed radius of group patch (pre-trimming). -/
def Gr.width : ℝ := 1 / 1000

/-- Normalized dither coordinate. -/
def Gr.dye {d : ℕ} (g : Gr d) : ℝ :=
  (g.zeta - 1) / (2 * width) + 1/2

def Tile.score {D : Three.Dim} (y : Tile D) := y.1.gr.dye
def Tile.delay {D : Three.Dim} (y : Tile D) := y.1.gr.timeFactor

namespace Problem
open Processor (Codec)
open NC (Late)

variable {P : Problem}

/-- Point on the terminal cut of the outgoing half flight.
This is the physical step marker. The processor output section,
`q.state true x`, is not used directly to launch or sweep. -/
def Query.point (q : P.Query) (x : Tile P.D) : Phase P.D.Body P.D.d :=
  (q.dispatch (q.panel x.1.gr.zeta) .future).state (q.e,(q.ang,x.1),x.2)

/-- Pier at the given end of the edge departing here. -/
def Query.pier (q : P.Query) : Side → P.Query
  | .future => q
  | .past => q.next

/-- Two panels used to schedule a flight. -/
def Query.booking (q : P.Query) (ζ : ℝ) : P.Bridge :=
  ⟨q, fun s => (q.pier s).panel ζ⟩

def Query.gap (q : P.Query) := ((q.h : ℝ) ^ (90 : ℕ))⁻¹

def Query.priceError (q : P.Query) := ((q.h : ℝ) ^ (30 : ℕ))⁻¹

/-- Archive across all queries. -/
structure Linkage (P : Problem) where
  track : P.Query → Set (Tile P.D)
  core : P.Query → Set (Tile P.D)
  arrive : P.Query → Tile P.D → Tile P.D
  count : P.Query → Tile P.D → ℕ
  key : P.Query → Tile P.D → Key P.D.d
  /-- Common target mass. -/
  mass : ℝ
  /-- Target mass near central delay. -/
  pad : ℝ → ℝ
  deriving Inhabited

namespace Linkage

variable (w : Linkage P)

/-- On departure and arrival, the actual group stays in the patch, and
the local panel is robust. -/
structure Secure (q : P.Query) (x : Tile P.D) : Prop where
  patch : dist x.1.gr (gb _) < Gr.width
  delay : x.delay ∈ Icc (1/100) 100
  score : x.score ∈ Icc 0 1
  clear : Predict.Clear q.cuts x.1.gr.zeta q.a⁻¹
  eligible : x ∈ q.eligible

def bridge (q : P.Query) (x : Tile P.D) := q.booking x.1.gr.zeta

def booking (q : P.Query) (x : Tile P.D) : Booking P.D := (x.1, w.key q x)

/-- Track points arise by bookings in range (see also `Good.booked`). -/
structure Passage (q : P.Query) (x : Tile P.D) : Prop where
  src : Secure q x
  dst : Secure q.next (w.arrive q x)
  departure : (bridge q x).port .future (w.count q x) (w.booking q x) = x
  arrival : (bridge q x).port .past (w.count q x)
    ((bridge q x).flip .future (w.count q x) (w.booking q x)) = w.arrive q x
  panel : (bridge q x).p .past = q.next.panel (w.arrive q x).1.gr.zeta
  drift : |(w.arrive q x).delay - x.delay| ≤ q.priceError
  dither : 4 * |x.score - (w.arrive q x).score| ≤ q.next.gap

/-- Per-step properties. Core provides stop guards for the decision at the
*next* query, using departure score. -/
structure At (q : P.Query) : Prop where
  track : MeasurableSet (w.track q)
  core : MeasurableSet (w.core q)
  sub : w.core q ⊆ w.track q
  carries : Carries q.flux q.next.flux (w.arrive q) (w.track q)
  finite : q.flux (w.track q) ≠ ⊤
  loss : q.flux.real (w.track q \ w.core q) ≤ q.priceError
  law ⦃S : Set ℝ⦄ : MeasurableSet S → S ⊆ Icc 0 1 →
    |q.flux.real (w.track q ∩ Tile.score ⁻¹' S) - w.mass * volume.real S| ≤ q.priceError
  window ⦃δ : ℝ⦄ : 0 < δ →
    w.pad δ - q.priceError ≤ q.flux.real (w.track q ∩ {x | |x.delay - 1| < δ})
  passage ⦃x⦄ : x ∈ w.track q → w.Passage q x
  guard ⦃x⦄ : x ∈ w.core q → q.next.gap ≤ |x.score - q.x.q q.next.i.toNat|

/-- Meeting codecs, on scenarios including outcomes with specified base.
First codec describes the input point. Second will mesh with the next
departure track upon realizing a discrete stretch; allows super-errors
in decoded virtual coordinates. In case of missing, apply *before* any
miss translation.

`q` here is the meeting (processor query). -/
def Paired {α : Type} (S : Late P.Outer α) (q : α → P.Query)
    (x : α → Tile P.D) (c : α → Seat P.D.p P.D.d) : Prop :=
  let a := fun i => (q i).a
  ∃ (e f : α → Codec P.D) (k : α → ℤ) (Y : α → P.D.Z),
    Codec.Good S a e ∧ Codec.Good S a f ∧ Codec.Stretch S a e f ∧
    Codec.Bounded S e k Y (3/2) ∧
    (∀ᶠ i in S.l, (x i).2 = (e i).decode (k i) (Y i)) ∧
    ∀ k' Y',
      Codec.Bounded S f k' Y' 2 →
      Tiny S.l a (fun i => (f i).standard (k' i) - (e i).standard (k i)) →
      Tiny S.l a (Y' - Y) →
      ∀ z' : α → P.D.Z,
        Tiny S.l S.L (fun i => z' i - (f i).decode (k' i) (Y' i)) →
        ∀ᶠ i in S.l, (c i, z' i) ∈ w.track (q i)

/-- Splicing after re-selecting schedules: exact agreement with a
sufficient prefix of auxiliary bits. -/
def Replays : Prop :=
  ∃ B : Three.Knobs → ℕ, ∀ᶠ q in P.queries, ∀ τ : Ghost,
    τ.label q.x.c (B q.k * q.n) = q.x.ghost.label q.x.c (B q.k * q.n) →
      w.track (q.withGhost τ) = w.track q ∧
      (q.withGhost τ).point = q.point ∧
      (q.withGhost τ).density = q.density

structure Good : Prop where
  mass_pos : 0 < w.mass
  pad_pos ⦃δ : ℝ⦄ : 0 < δ → 0 < w.pad δ
  local_properties : ∀ᶠ q in P.queries, w.At q

  booked ⦃α : Type⦄ ⦃l : Filter α⦄ ⦃q : α → P.Query⦄ ⦃x : α → Tile P.D⦄ :
    Tendsto q l P.queries → (∀ᶠ i in l, x i ∈ w.track (q i)) →
    Bridge.Booked l (fun i => bridge (q i) (x i)) (fun i => w.count (q i) (x i))
      (fun i => (x i).1) (fun i => w.key (q i) (x i))
  process ⦃α : Type⦄ ⦃S : Late P.Outer α⦄ ⦃q : α → P.Query⦄
      ⦃y : α → Tile P.D⦄ ⦃c : α → Seat P.D.p P.D.d⦄ :
    let x := fun i => w.arrive (q i).prev (y i)
    (∀ᶠ i in S.l, S.n i = (q i).n) →
    (∀ᶠ i in S.l, y i ∈ w.core (q i).prev) →
    Tiny S.l S.L (fun i => c i - (x i).1) →
    Observed S q (fun i => (x i).1) →
    Observed S q c →
    w.Paired S q x c
  replay : w.Replays

end Linkage

def link (P : Problem) := select (Linkage.Good (P := P))

abbrev Linked (P : Problem) := P.link.Good

end Problem
end OAI.MathematicalPhysics.NewtonianGravity.One
