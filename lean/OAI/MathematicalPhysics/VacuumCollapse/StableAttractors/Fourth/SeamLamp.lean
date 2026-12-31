module
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthRunBook
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FourthAxialComplex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSymbol
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Polarized seam waves

Specifications for the seam columns (`Book` waves). We don't just
solve with a prescribed leading polarization. We need the actual
**reading** of the finished column in a block. Depending on block
this is the wave itself, its shear components in a screen,
its (differential) constraint, or the vector
generating this pure gauge column. For the screen and gauge columns we
also need negligible constraint through the short slab, independently of
any vacuum accuracy.

Each reading is normalized by a position-dependent map (subpower conditioning)
and a scalar weight involving the actual frequency,
`√(Seam.mass ...)`. On the center ray the normalized reading
follows a matrix, called the `lamp`. We use a formulation also accounting
for variation across a packet, and freezing the position in the map.

The lamp acts between finite-dimensional Euclidean fibers.
Forward it satisfies our rate bound. Backward, its inverse satisfies the bound.
These estimates are exact up to a power-small error (due to the freezing above).

See ESplice. Here:
* `readBlock`, `Leaf.Test` and `Leaf.Display` define leading readings;
* `Leaf.special` covers the special properties (only in screen/gauge);
* `LitBook.Lit` is our requirement on the whole book, including
  the general wave properties `Book.Works`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Cases on a single block. -/
@[elab_as_elim]
def Shape.visit {motive : (k : Shape) → k.Block → Sort*}
    (c : motive .c 0) (x : motive .x 0)
    (constraint : motive .red 0) (shear : motive .red 1) (gauge : motive .red 2) :
    ∀ (k : Shape) (b : k.Block), motive k b
  | .c => Fin.cases c (fun i => i.elim0)
  | .x => Fin.cases x (fun i => i.elim0)
  | .red => Fin.cases constraint (Fin.cases shear (Fin.cases gauge (fun i => i.elim0)))

namespace Run
open scoped Price
open ER
open Ep (K)

abbrev Color (k : Shape) (b : k.Pair) := EuclideanSpace ℂ (Slot k b)

/-- Observation on the center ray, with screen and a nearby reference event. -/
structure Sight where
  center : X 4
  screen : Basis2 ℝ
  refPt : X 4

/-- Map to colors, at a reference event. -/
abbrev Palette (k : Shape) := (b : k.Pair) → X 4 → (Slot k b → ℂ) ≃L[ℂ] Color k b

/-- Supplementary data at a tile and block. -/
structure Ink (k : Shape) (b : k.Pair) where
  lamp : Sight → Color k b ≃L[ℂ] Color k b
  /-- Gauge vector amplitudes, used only for pure gauge columns. -/
  shade : Slot k b → X 4 → Four ℂ

variable [Epoch]

/-- Small power permitted in looking at a lamp or freezing its palette. -/
@[price_unfold] def blur : ℝ := Ep.a * Ep.dr / 100

section
variable [Cur]

/-- A `Book` with a palette common to the book, and additional data per tile. -/
structure LitBook (R : Region) (k : Shape) extends Book R k where
  palette : Palette k
  ink : ℝ → R.Tile → (b : k.Pair) → Ink k b

variable {R : Region} {k : Shape}

def mainAtom (s : ℝ) (j : R.Tile) (b : k.Pair) (i : Slot k b) : Atom R k :=
  ⟨s, j, .inr ⟨b, i⟩⟩

/-- Reading on the indicated block, given a one-copy wave and a witness vector. -/
def readBlock (R : Region) (k : Shape) (b : k.Block) :
    (X 4 → k.Idx → ℂ) → (X 4 → Four ℂ) → Basis2 ℝ → X 4 → Fin (k.dim b) → ℂ :=
  Shape.visit
    (fun u _ _ => u)
    (fun u _ _ => u)
    (fun u _ _ => R.frozen.linCℂ R.host u)
    (fun u _ e x => Raw.readTT (fun i j => e i j) (u x))
    (fun _ v _ => v) k b

/-- A tile and a block with its amplitudes and ink. -/
structure Leaf (R : Region) (k : Shape) (b : k.Pair) where
  s : ℝ
  tile : R.Tile
  amp : Slot k b → k.Field
  ink : Ink k b

def LitBook.leaf (B : LitBook R k) (s : ℝ) (j : R.Tile) (b : k.Pair) : Leaf R k b :=
  ⟨s, j, (fun i => B.amp (mainAtom s j b i)), B.ink s j b⟩

namespace Leaf
variable {b : k.Pair} (L : Leaf R k b)

/-- Representatives for common geometric data of a leaf. -/
def a : Atom R k := mainAtom L.s L.tile b 0

def wave (i : Slot k b) : k.Field :=
  WKB.wave L.a.φ L.a.M (L.amp i)

/-- The potential pure-gauge vector field. -/
def vector (i : Slot k b) : X 4 → Four ℂ :=
  WKB.wave L.a.φ L.a.M (L.ink.shade i)

def read (i : Slot k b) : Basis2 ℝ → X 4 → Slot k b → ℂ :=
  readBlock R k (ofLex b).2 (Twin.row (ofLex b).1 (L.wave i)) (L.vector i)

def span (d : ℝ) : Set (X 4) := {x | |x 0 - L.s| ≤ 8*d}

/-- Where to test a lamp. -/
structure Test (d : ℝ) (z : Sight) : Prop where
  time : z.center ∈ L.span d
  ray : Seam.endpt (tensor R.host) L.s L.a.z (z.center 0) = z.center
  screen : Raw.Screen (R.host z.center) (WKB.cov L.a.φ z.center) z.screen
  size : ‖z.screen‖ ≤ K.val ^ blur
  near : dist z.refPt z.center ≤ K.val ^ (-blur)

/-- Leading reading: normalized by palette and the square root of mass.
Evaluation and mass can be taken at different points near the ray. -/
structure Display (P : Palette k) (z : Sight) : Prop where
  forward : L.s ≤ z.center 0 →
    ‖(L.ink.lamp z).toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (z.center 0 - L.s)) + K.val ^ (-blur/2)
  backward : z.center 0 ≤ L.s →
    ‖(L.ink.lamp z).symm.toContinuousLinearMap‖ ≤
      Real.exp (k.rate R * (L.s - z.center 0)) + K.val ^ (-blur/2)
  reading (i : Slot k b) (x y : X 4) (e : Basis2 ℝ) :
    dist x z.center ≤ K.val ^ (-0.9*R.mesh) →
    dist y z.center ≤ K.val ^ (-0.9*R.mesh) →
    dist e z.screen ≤ K.val ^ (-0.9*R.mesh) →
    ‖(√(Seam.mass (tensor R.host) L.s L.a.z.2 y)) • P b z.refPt (L.read i e x) -
      WKB.carrier L.a.φ L.a.M x •
      R.grid.bump L.tile.1 (Seam.foot (tensor R.host) L.s (x, L.a.z.2)) •
      L.ink.lamp z (EuclideanSpace.single i 1)‖ ≤ K.val ^ (-R.mesh/2)

end Leaf
end

variable {R : Region}

namespace Leaf

/-- Constraint is negligible on the whole short slab. -/
def constrained (d : ℋ ℝ) {b : Shape.red.Pair} (L : ℋ (Leaf R .red b)) : Prop :=
  ∀ i : Slot .red b,
    (View.of K (L.span d)).Null (R.frozen.linCℂ R.host (Twin.row (ofLex b).1 (L.wave i)))

structure Shear (d : ℋ ℝ) (m : ℝ) (c : Bool) (L : ℋ (Leaf R .red (Shape.red.pair c 1))) : Prop where
  constraint : constrained d L
  tame (i : Fin 2) (x : ℋ (X 4)) :
    K.Tame x R.mesh (-m/2) (Twin.row c (L.amp i))

structure Gauge (d : ℋ ℝ) (m : ℝ) (c : Bool) (L : ℋ (Leaf R .red (Shape.red.pair c 2))) : Prop where
  constraint : constrained d L
  localized (i : Fin 4) :
    WKB.Pack K Set.univ (L.a.lot d).tube R.mesh (-m/2) (L.ink.shade i)
  pure : Ev (∀ i, Set.EqOn (Twin.row c (L.wave i)) (R.frozen.Jℂ R.host (L.vector i)) (L.span d))

def special (d : ℋ ℝ) (m : ℝ) (c : Bool) (k : Shape) (b : k.Block) :
    (ℋ (Leaf R k (k.pair c b))) → Prop :=
  Shape.visit (fun _ => True) (fun _ => True) (fun _ => True)
    (Shear d m c) (Gauge d m c) k b

variable {k : Shape} {b : k.Pair}

structure Lit (d : ℋ ℝ) (m : ℝ) (P : ℋ (Palette k)) (L : ℋ (Leaf R k b)) : Prop where
  zero : (ofLex b).1 = true → Ev (∀ i, Twin.row false (L.wave i) = 0)
  special : special d m (ofLex b).1 k (ofLex b).2 L
  display : Ev (∀ z, L.Test d z → L.Display P z)
  bound (z : ℋ Sight) : Ev (L.Test d z) → K.Bd 0 (L.ink.lamp z).toContinuousLinearMap

end Leaf

structure LitBook.Lit (c : Clock) {k : Shape} (C : ℋ (Coupler k)) (x : ℝ)
    (B : ℋ (LitBook R k)) : Prop where
  works : Book.Works c C x B.toBook
  palette (b : k.Pair) (p : ℋ (X 4)) : Ev (R.safeAt (0.25*c.δ) p) →
    K.Bd 0 (B.palette b p).toContinuousLinearMap ∧
    K.Bd 0 (B.palette b p).symm.toContinuousLinearMap
  lit (s : ℋ ℝ) (j : ℋ R.Tile) (b : k.Pair) :
    Ev (R.safeAt (0.75*c.δ) (B.leaf s j b).a.pt) →
    ∀ m ∈ Set.Icc (R.base/4) (2*x), K.Mag m (B.leaf s j b).a.M →
      Leaf.Lit c.d m B.palette (B.leaf s j b)

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
