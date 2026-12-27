module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# Loose shifted lattices — definitions

Use `open OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2`. The basic structure:
```
variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
```

A version of H2 "Shifted lattices" flexible under completion,
pointed ultralimits (including non-tight part), change of origin,
and variations in absolute normalizations. Any mass ≥0.

`Loose` requires that sorting a pair into its meet and join is nonexpansive
for the ℓ² product metric. `Tight` requires, for each x, that the union
of the order intervals between shifts of x is dense.
-/
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2

/-- Monotone valuation and real translations. -/
class Shifted (X : Type*) [Lattice X] where
  mass : ℝ
  vol : X → ℝ
  shift : ℝ → X → X
  mass_nonneg : 0 ≤ mass
  vol_mono : Monotone vol
  vol_modular (x y : X) : vol (x ⊓ y) + vol (x ⊔ y) = vol x + vol y
  shift_zero (x : X) : shift 0 x = x
  shift_shift (s t : ℝ) (x : X) : shift s (shift t x) = shift (s + t) x
  vol_shift (t : ℝ) (x : X) : vol (shift t x) = vol x + t * mass
  shift_mono {s t : ℝ} {x y : X} : s ≤ t → x ≤ y → shift s x ≤ shift t y

export Shifted (mass vol shift mass_nonneg vol_mono vol_modular shift_zero shift_shift
  vol_shift shift_mono)
attribute [simp] shift_zero shift_shift vol_shift

variable {X : Type*} [Lattice X] [Shifted X]

/-- Optional normalization by an origin. -/
class Based (X : Type*) [Lattice X] [Shifted X] [Zero X] : Prop where
  vol_zero : vol (0 : X) = 0

export Based (vol_zero)
attribute [simp] vol_zero

/-- Directed gap, measuring failure of x ≤ y. -/
def gap (x y : X) := vol (x ⊔ y) - vol y

/-- y is bounded between shifts of x. Equivalence relation. -/
def Bound (x y : X) := ∃ R, 0 ≤ R ∧ shift (-R) x ≤ y ∧ y ≤ shift R x

/-- Clip y within shift radius R of x (usual meaning for R ≥ 0). -/
def crop (x : X) (R : ℝ) (y : X) := (y ⊔ shift (-R) x) ⊓ shift R x

/-- Loose: sorting contraction, shifted distance formula. -/
class Loose (X : Type*) [Lattice X] [Shifted X] [MetricSpace X] : Prop where
  dist_sq_sort (x y z w : X) :
    dist (x ⊓ y) (z ⊓ w) ^ 2 + dist (x ⊔ y) (z ⊔ w) ^ 2 ≤
    dist x z ^ 2 + dist y w ^ 2
  dist_sq_shift (t : ℝ) (x y : X) :
    dist (shift t x) y ^ 2 = dist x y ^ 2 + 2*t*(vol x - vol y) + t^2 * mass X

export Loose (dist_sq_sort dist_sq_shift)

variable [MetricSpace X]

/-- y is approximable by points bounded relative to x. Equivalence relation when loose. -/
def Near (x y : X) := y ∈ closure {z | Bound x z}

class Tight (X : Type*) [Lattice X] [Shifted X] [MetricSpace X] : Prop where
  near : ∀ x y : X, Near x y

export Tight (near)

/-- Indicator. The Shift theory shows in complete loose tight based cone
these form a complete length lattice, and every point is canonically a score on it. -/
structure IsInd [Zero X] (x : X) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ shift 1 0
  dist_sq : dist 0 x ^ 2 = vol x

/-- Type of indicators. Uses the LENGTH metric (in the cone case). -/
@[ext] structure Inds (X : Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X] where
  val : X
  isInd : IsInd val

instance [Zero X] : CoeOut (Inds X) X := ⟨Inds.val⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
