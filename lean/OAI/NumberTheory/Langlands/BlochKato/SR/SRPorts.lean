module

public import OAI.NumberTheory.Langlands.BlochKato.SR.HalfDist
public import OAI.Probability.Langlands.Cov.Chart
public import OAI.NumberTheory.Langlands.DegreesPair

/-!
# Geometric interface for the central upper bound

Paper 9 SR. Geometry provided by the chart and pressure constructions,
stripped down to what is needed for the closing argument (§40–56 in SR).

We package **one orientation at a time**, using coordinates
`(A, B, A-dummy, B-dummy)`. The two orientations will not have to be in the
same space: we will *only* need compatibility of certain scalar values
(`Ports.Mirror`).

Throughout this file:

* `ι` indexes the coordinates in one marker block (e.g. entries of an n-by-n matrix).
* Chart input is **precision**, not covariance. `s, r` in the chart denote log precisions.
  When `r` denotes a log radius instead, the corresponding chart argument is `-2 * r`.
* We use unscaled degrees here (before the Λ normalizations of the last sections).

These structures are part of an interface: this file does *not* capture
spectral or Legendre requirements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Probability.Langlands

open scoped _root_.Matrix ComplexOrder

/-- Space with two degrees satisfying nonnegative surplus. -/
structure Deck where
  X : Type
  [metric : MetricSpace X]
  [cat : CAT0 X]
  [complete : CompleteSpace X]
  d : DegreePair X
  reserve : d.HasReserve 0

attribute [instance] Deck.metric Deck.cat Deck.complete

/-- Surplus at times `a,b`. -/
def Deck.S (D : Deck) (a b : ℝ) (x : D.X) : ℝ :=
  D.d.surplus a b x / (a * b)

/-- Ground space: hidden register without main markers. -/
structure Ground where
  X : Type
  [metric : MetricSpace X]
  [cat : CAT0 X]
  [complete : CompleteSpace X]
  o : X

attribute [instance] Ground.metric Ground.cat Ground.complete


abbrev PairIx (ι : Type) := ι ⊕ ι
abbrev FullIx (ι : Type) := PairIx (PairIx ι)

variable {ι : Type}

/-- Diagonal log precisions, using dummy precision 1. -/
def axisPt [DecidableEq ι] (s r : ℝ) : Cov.Point (FullIx ι) :=
  Cov.diag (Sum.elim (Sum.elim (fun _ ↦ s/2) (fun _ ↦ r/2)) (fun _ ↦ 0))

def HasDummy (M : Cov.Point (PairIx ι)) (P : Cov.Point (FullIx ι)) : Prop :=
  ∃ R : Cov.Point (PairIx ι), P.val = Matrix.fromBlocks M.val 0 0 R.val

def ixH : ι → FullIx ι := fun i ↦ .inl (.inl i)
def ixV : ι → FullIx ι := fun i ↦ .inl (.inr i)

def BlockLE (e : ι → FullIx ι) (P Q : Cov.Point (FullIx ι)) : Prop :=
  (Q.val.submatrix e e - P.val.submatrix e e).PosSemidef

/-- Chart over the ground with two active and two passive markers. -/
structure Ports (ι : Type) [Fintype ι] [DecidableEq ι] (G : Ground) where
  D : Deck
  ins : G.X → Cov.Point (FullIx ι) → D.X
  chart (x y : G.X) (P Q) :
    dist (ins x P) (ins y Q) ^ 2 = dist x y ^ 2 + dist P Q ^ 2 / Fintype.card ι
  horiz (x : G.X) {P Q t} : BlockLE ixH P Q → 0 < t →
    D.d.h.M t (ins x Q) ≤ D.d.h.M t (ins x P)
  vert (x : G.X) {P Q t} : BlockLE ixV P Q → 0 < t →
    D.d.v.M t (ins x Q) ≤ D.d.v.M t (ins x P)
  dummy (x : G.X) {P Q a b} (M) : HasDummy M P → HasDummy M Q → 0 < a → 0 < b →
    D.S a b (ins x P) = D.S a b (ins x Q)
  growth : ∃ C : ℝ, ∀ x P,
    D.d.h.M 1 (ins x P) ≤ C * (1 + dist x G.o) ∧
    D.d.v.M 1 (ins x P) ≤ C * (1 + dist x G.o)

variable [Fintype ι] [DecidableEq ι] {G : Ground}

namespace Ports

variable (p : Ports ι G)

def ax (x : G.X) (s r : ℝ) : p.D.X := p.ins x (axisPt s r)

/-- Horizontal value at ground state x, time a, log precision s. -/
def H (x : G.X) (a s : ℝ) : ℝ := p.D.d.h.M a (p.ax x s 0)

/-- Vertical value at ground state x, time b, log precision r. -/
def V (x : G.X) (b r : ℝ) : ℝ := p.D.d.v.M b (p.ax x 0 r)

/-- Surplus. -/
def S (x : G.X) (a b s r : ℝ) : ℝ := p.D.S a b (p.ax x s r)

/-- Minimal compatibility with another chart with axes swapped. -/
structure Mirror (q : Ports ι G) : Prop where
  horiz (x : G.X) {a} (s) : 0 < a → p.H x a s = q.V x a s
  vert (x : G.X) {b} (r) : 0 < b → p.V x b r = q.H x b r
  both (x : G.X) {a b} (s r) : 0 < a → 0 < b → p.S x a b s r = q.S x b a r s

/-- Projection compatibility needed for the menu inequality (§44).
The lemma it is used for replaces pairing of gradients with an actual
horizontal proximal step.

Geometric content in terms of activations A (and dummy) and B:
`p.ax x s r = A_s (B_r x) = B_r (A_s x)`, and for fixed vertical
time and precision, we take the step \(w_\alpha\) toward the vertical
proximal output. All in the A-image; step independent of s before
applying A. Projecting to B-image inside A-image (defines `x'`)
also works against targets outside A-image but still in B-image.
Horizontal proximal output is one such target.
-/
def Projection : Prop :=
  ∀ (x : G.X) {b} (r) {α}, 0 < b → 0 ≤ α → α ≤ 1 →
    ∃ x' : G.X, ∀ s,
      let z := p.ax x s r
      let z' := p.ax x' s r
      let w := interp z (p.D.d.v.prox b z) α
      (∀ y, dist z' (p.ax y s r) ≤ dist w (p.ax y s r)) ∧
      ∀ a, 0 < a → dist z' (p.D.d.h.prox a z) ≤ dist w (p.D.d.h.prox a z)

/-- Warm the ground point and activation by u. -/
def Warming (K : ℝ) : Prop :=
  ∀ (x : G.X) (s) {u t}, 0 ≤ u → 0 < t → ∃ y : G.X,
    dist y G.o ≤ dist x G.o + K * u ∧
    p.H x t s + p.V x t s ≤ p.H y (2*t) (s+2*u) + p.V y (2*t) (s+2*u)

/-- Pressure upper comparison, packaged with the correction that
will be used in the optimization. The target `π` for the surplus budget
is ρ up to small errors.

An example of the `credit` rule to explain units. Use
`corr x L = g(x − L) − ℓ(x − L) − ζ L`
with ℓ measuring longitude on an ambient space with a heat line
factor (squared speed R), and g a K'‐Lipschitz function.
Then `π = R − K'^2 − 2ζ` works by completing a square.

No negative L needed.
-/
structure Pressure (K π : ℝ) where
  corr : G.X → ℝ → ℝ
  init : corr G.o 0 = 0
  lip (x y : G.X) {L M} : 0 ≤ L → 0 ≤ M →
    |corr y M - corr x L| ≤ K * (dist y x + |M-L|)
  credit (x y : G.X) {L δ} : 0 ≤ L → 0 < δ →
    corr x L + (π / 4) * δ ≤ corr y (L + δ/2) + dist y x ^ 2 / δ
  upper {B ε : ℝ} : 0 < B → 0 < ε → ∃ C : ℝ, ∀ (x : G.X) {L t},
    0 ≤ L → 0 < t → t ≤ 1 →
    p.H x t (-B+2*L) + p.V x t (-B+2*L) + corr x L ≤ C + ε * (dist x G.o + L)

end Ports

/-! ## Strip for the recurrence

Geometry-only part of the interface. The strip is an extra space,
activating just a horizontal marker together with some dummies,
using the special precision form of SR §45. Of its chart we only
keep the lines given by simultaneously scaling the precision;
`r` is then log radius, `-2*r` corresponding log precision
at the main marker. -/

structure Strip where
  D : Deck
  o : D.X
  C : ℝ
  C_pos : 0 < C
  M : ℝ
  M_pos : 0 < M

/-- Trajectory over a strip, with vertical proximal time 1 / n². -/
structure Strip.Train (T : Strip) (p : Ports ι G) (n : ℝ) where
  y : ℕ → G.X
  a : ℕ → ℝ → T.D.X
  step (j r) : T.D.d.v.prox (1 / n^2) (a j r) = a (j+1) r
  link (j r) {t} : 0 < t → p.H (y j) t (-2*r) = T.D.d.h.M t (a j r)
  speed (j r s) : dist (a j r) (a j s)^2 = T.M * (r-s)^2
  start : dist (a 0 0) T.o ≤ T.C * n
  move (j : ℕ) : dist (y j) G.o ≤ T.C * (1 + j / n^2)
  cold (j : ℕ) {r} : 16*n ≤ r → -1 ≤ p.H (y j) (Real.exp (-r)) (-2*r)

end OAI.NumberTheory.Langlands.BlochKato.SR

/-! # Station notation -/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Station: a choice of times and input for joint envelope. -/
structure Station (D : Deck) where
  a : ℝ
  b : ℝ
  x : D.X
  ha : 0 < a
  hb : 0 < b

namespace Station
variable {D : Deck} (j : Station D)

def z : D.X := (D.d.mix j.a j.b).prox 1 j.x
def p : D.X := D.d.h.prox j.a j.x
def q : D.X := D.d.v.prox j.b j.x
def h : ℝ := D.d.h.M j.a j.x
def v : ℝ := D.d.v.M j.b j.x

/-- Normalized surplus. -/
def S : ℝ := D.S j.a j.b j.x

/-- Vertical proximal gap at the joint output, less the mandatory
squared-distance cost. -/
def vgap : ℝ :=
  j.b * (j.v - D.d.v j.z) + halfDist j.x j.z - halfDist j.q j.z

end Station
end OAI.NumberTheory.Langlands.BlochKato.SR

/-! # Two-sided game (geometry) -/

namespace OAI.NumberTheory.Langlands.BlochKato.SR

/-- Game: two compatible orientations. -/
structure Game (ι : Type) [Fintype ι] [DecidableEq ι] where
  G : Ground
  p : Ports ι G
  q : Ports ι G
  mirror : p.Mirror q

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Geometric input for pressure maximization; does not presuppose
a witness from the recurrence. -/
structure Game.Challenge (g : Game ι) (K π : ℝ) : Prop where
  projection : g.p.Projection
  warming : g.p.Warming K
  pressure : Nonempty (g.p.Pressure K π)

end OAI.NumberTheory.Langlands.BlochKato.SR
