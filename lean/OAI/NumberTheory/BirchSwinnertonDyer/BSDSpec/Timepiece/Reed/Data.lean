module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Nat.Prime.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter Topology

namespace BSDSpec.Timepiece.Reed

/-! ## Length conventions -/

variable {C : Type 1} [SmallCategory C] [Abelian C] {X Y : C}

def mass (len : C → ℝ) (A : Subobject X) := len ↑A

def colen (len : C → ℝ) (A : Subobject X) := len X - mass len A

def rank (len : C → ℝ) (f : X ⟶ Y) := mass len (imageSubobject f)

def gap (len : C → ℝ) (A B : Subobject X) :=
  mass len (A ⊔ B) - mass len (A ⊓ B)

def push (A : Subobject X) (f : X ⟶ Y) := imageSubobject (A.arrow ≫ f)

def pull (f : X ⟶ Y) (A : Subobject Y) := (Subobject.pullback f).obj A

/-- Additive finite length, positive on nonzero objects; gap completeness. -/
structure Gauge (len : C → ℝ) : Prop where
  iso {X Y : C} (e : X ≅ Y) : len X = len Y
  nonneg (X : C) : 0 ≤ len X
  zero (X : C) : len X = 0 ↔ IsZero X
  exact (S : ShortComplex C) : S.ShortExact → len S.X₂ = len S.X₁ + len S.X₃
  complete (X : C) : ∃ _ : MetricSpace (Subobject X),
    (∀ A B : Subobject X, dist A B = gap len A B) ∧ CompleteSpace (Subobject X)

/-! ## Windows and shortening -/

/-- Available coefficient levels: positive integers from 1 up to some
finite or infinite maximum. Can optionally include 0. -/
structure Levels where
  set : Set ℕ
  low : 1 ∈ set
  down {m n} : 1 ≤ n → n ≤ m → m ∈ set → n ∈ set

namespace Levels

/-- Coefficient level and duration parameter. -/
structure Index (L : Levels) where
  m : ℕ
  mem : m ∈ L.set
  D : ℝ

variable {L : Levels}

def Index.dur (i : L.Index) := max i.D 0

def Index.atDepth (i : L.Index) (d : ℝ) : L.Index := ⟨i.m, i.mem, d⟩

instance : Preorder L.Index where
  le i j := i.m ≤ j.m ∧ i.D ≤ j.D
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩

end Levels

structure Windows (p : Nat.Primes) (len : C → ℝ) (L : Levels) where
  V : L.Index → C
  lower {i j} : j ≤ i → (V i ⟶ V j)
  lower_id (i) : lower (le_refl i) = 𝟙 _
  lower_lower {i j k} (h : j ≤ i) (h' : k ≤ j) :
    lower h ≫ lower h' = lower (h'.trans h)
  epi {i j} (h : j ≤ i) : Epi (lower h)
  /-- Coefficient quotient. Includes p^m = 0 by taking equal levels. -/
  red {i j : L.Index} (h : j ≤ i) (eq : j.D = i.D) :
    kernelSubobject (lower h) = imageSubobject (((p : ℕ)^j.m) • 𝟙 (V i))
  weight : ℝ
  weight_pos : 0 < weight
  length (i) : len (V i) = weight * i.m * i.dur

variable {p : Nat.Primes} {L : Levels} {len : C → ℝ}

/-- Depth at least d. -/
def Windows.tail (W : Windows p len L) (i : L.Index) (d : ℝ) : Subobject (W.V i) :=
  kernelSubobject (W.lower (j := i.atDepth (min i.D d)) ⟨le_rfl, min_le_left ..⟩)

/-! ## Test vocabulary

K is intended to be Cp. -/

/-- A center presented in either of the two coordinate charts (ordinary,
or reciprocal when rev is true). -/
structure Center (K : Type) [NormedField K] where
  rev : Bool
  z : K
  integral : ‖z‖ ≤ 1

/-- Closed ball (keeps its presentation). -/
structure Ball (K : Type) [NormedField K] where
  center : Center K
  depth : ℝ
  nonneg : 0 ≤ depth

variable {K : Type} [NormedField K]

def Center.zero (rev : Bool) : Center K := ⟨rev, 0, by simp⟩

def Ball.unit : Ball K := ⟨.zero false, 0, le_rfl⟩

def Ball.Rational (b : Ball K) := ∃ q : ℚ, b.depth = ↑q

/-- A test: one disc per marker, unit discs by default, and a common
valuation threshold (`cost`). Only tests with rational ball depths
will matter in the statement. -/
structure Test (K : Type) [NormedField K] (M : Type) where
  balls : M → Ball K
  finite : Set.Finite {μ | balls μ ≠ .unit}
  cost : ℝ

variable {M I : Type}

def Test.Rational (T : Test K M) := ∀ μ, (T.balls μ).Rational

def Test.On (T : Test K M) (a : I → M) :=
  {μ | T.balls μ ≠ .unit} ⊆ Set.range a

def Test.tail (d : ℝ) : Test K M := ⟨fun _ => .unit, by simp, d⟩

open Classical in
def oneTest (μ : M) (b : Ball K) (d : ℝ) : Test K M where
  balls ν := if ν = μ then b else .unit
  finite := (Set.finite_singleton μ).subset (by
    intro ν h
    by_contra hv
    exact h (_root_.ite_eq_right hv))
  cost := d

/-! ## Test data -/

/-- Marker widths and test subobjects. -/
structure Stack (K : Type) [NormedField K] (M : Type) (W : Windows p len L) where
  width : M → ℝ
  width_pos (μ) : 0 < width μ
  cut (i : L.Index) : Test K M → Subobject (W.V i)

def Wide (w : M → ℝ) (E : Set M) := ∀ cap : ℝ, ∃ μ ∈ E, cap < w μ

variable {W : Windows p len L}

def Stack.strict (S : Stack K M W) (i) (F : Finset (Test K M)) :=
  F.inf (S.cut i)

/-- Respects both shortenings; at a fixed coefficient level, maps
onto the cut at each shorter duration; open through the test threshold
(for negative threshold: trivial condition on the tested vector,
i.e. the whole window passes the test). -/
structure IsCut (S : Stack K M W) (T : Test K M) : Prop where
  lower {i j} (h : j ≤ i) : push (S.cut i T) (W.lower h) ≤ S.cut j T
  onto {i j : L.Index} (h : j ≤ i) (same : j.m = i.m) :
    push (S.cut i T) (W.lower h) = S.cut j T
  through (i) : W.tail i T.cost ≤ S.cut i T

end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
