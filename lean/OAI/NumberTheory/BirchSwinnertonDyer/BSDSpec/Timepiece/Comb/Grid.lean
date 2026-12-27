module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Matrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Comb grid

Axioms for axes subdivided into cells, and ring operators supported on finite
collections of axes. Typical application: `A = End W` in a length category.
`G.Frame I` is a configuration on distinct axes indexed by I.
Positive widths are represented simply as reals.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical

/-- Cell geometry on a single axis and one type of chart.
`high m a` projects, in cell m, to exponents ≥ a. -/
structure Rail (A : Type*) [Ring A] where
  scale : ℝ
  pos : 0 < scale
  high : ℤ → ℝ → A
  high_mul (m a b) : high m a * high m b = high m (max a b)
  high_start (m) : high m (m * scale) = 1
  high_stop (m) : high m (((m : ℝ) + 1) * scale) = 0

variable {A : Type*} [Ring A]

/-- Interval `[a,b)` (empty too if `a>b`). -/
def Rail.part (X : Rail A) (m : ℤ) (a b : ℝ) : A :=
  X.high m a - X.high m (max a b)

/-- At any node of the dyadic subdivision of the cell, the two pieces
are isomorphic, by maps supported on this axis. -/
def Rail.Binary (X : Rail A) (R : Subring A) : Prop :=
  ∀ (m : ℤ) (k i : ℕ), i < 2 ^ k →
    let a := X.scale * (m + (i : ℝ) / (2 ^ k))
    let b := X.scale * (m + ((i : ℝ) + 1) / (2 ^ k))
    let p := X.part m a ((a + b) / 2)
    let q := X.part m ((a + b) / 2) b
    ∃ s ∈ R, ∃ t ∈ R, s * t = p ∧ t * s = q

/-- Infinite axes; increasing support rings on finite subsets, commuting for
disjoint subsets. Cells and all projections live on one common reference object.
One cell size per type; isomorphic dyadic siblings; all rail data supported. -/
structure Grid (A : Type*) [Ring A] where
  Axis : Type
  infinite : Infinite Axis
  Kind : Type
  reg : Finset Axis → Subring A
  mono : Monotone reg
  commute {P Q} : Disjoint P Q → ∀ x ∈ reg P, ∀ y ∈ reg Q, Commute x y
  size : Kind → ℝ
  rail : Axis → Kind → Rail A
  scale_rail (i k) : (rail i k).scale = size k
  high_mem (i k m a) : (rail i k).high m a ∈ reg {i}
  binary (i k) : (rail i k).Binary (reg {i})

namespace Grid

/-- Configuration of charts on distinct axes. -/
structure Frame (G : Grid A) (I : Type) where
  axis : I ↪ G.Axis
  kind : I → G.Kind

/-- Pair of charts (ordered: false then true). -/
abbrev Pair (G : Grid A) := G.Frame Bool

variable {G : Grid A} {I : Type}

def Frame.along {J : Type} (F : G.Frame I) (e : J ↪ I) : G.Frame J :=
  ⟨e.trans F.axis, F.kind ∘ e⟩

def Frame.track (F : G.Frame I) (i : I) : Rail A := G.rail (F.axis i) (F.kind i)

def Frame.Supported [Fintype I] (F : G.Frame I) (x : LM I A) : Prop :=
  ∀ i j, x.entry i j ∈ G.reg (Finset.univ.map F.axis)

end Grid

variable [Calculus A]

/-- Project to a leaf strip on the indicated axis. -/
def Grid.Frame.strip {G : Grid A} {I : Type} (F : G.Frame I)
    (i : I) (a b : ℝ) : LM I A :=
  diagonal fun m => (F.track i).part (m i) a b

/-- Specification of the ≥t total-exponent cut in a cell pair:
identity on rectangles above, zero below. -/
def Rail.IsTotal (X Y : Rail A) (m n : ℤ) (t : ℝ) (z : A) : Prop :=
  (∀ a b, t ≤ a + b → z * (X.high m a * Y.high n b) = X.high m a * Y.high n b) ∧
  (∀ a b, a + b ≤ t → z * ((1 - X.high m a) * (1 - Y.high n b)) = 0)

/-- Total cuts. On pairs this will be **unique choice**:
`Grid.HasTotal` (a conclusion in our theorems). -/
def Rail.total (X Y : Rail A) (m n : ℤ) (t : ℝ) : A :=
  if h : ∃ z, X.IsTotal Y m n t z then h.choose else 0

def Grid.HasTotal (G : Grid A) : Prop :=
  ∀ (P : G.Pair) m n t, ∃! z, (P.track false).IsTotal (P.track true) m n t z

/-- Project to total exponents ≥ t. -/
def Grid.Frame.high {G : Grid A} (P : G.Pair) (t : ℝ) : LM Bool A :=
  diagonal fun m => (P.track false).total (P.track true) (m false) (m true) t

/-- Loss at most b for the total-exponent filtration. -/
def Loss {G : Grid A} (P : G.Pair) (x : LM Bool A) (b : ℝ) : Prop :=
  ∀ t, P.high (t - b) * (x * P.high t) = x * P.high t

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
