module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.EReal.Operations

/-!
# CAT(0): definitions

* `CAT0 X`: the squared distance comparison characterization. Completeness is *not* included;
  add `[CompleteSpace X]` when needed. We allow pseudometric spaces as an aid to constructions.
* `interp x y t`: geodesic interpolation (parameter clamped onto `[0,1]`).
* `CAT0Cone X`: a CAT(0) space with origin, admitting radial similarities of all positive ratios.
* `pairing`, `dilate`, `coneAdd`.
* `GeoConvex` sets, `GeoConvexOn`/`GeoConcaveOn` real functions on a subset,
  `EGeoConvex`/`EGeoConcave` extended-valued functions.

Operations are intrinsics computed from the distance alone (and origin in the cone case).
They make sense without assuming the class, though only used in CAT(0) spaces.
In pseudometric spaces they return arbitrary representatives modulo distance zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

section
variable {X : Type*} [Dist X]

/-- CAT(0) comparison property for an interpolation point. -/
def IsComparisonPoint (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist p z ^ 2 ≤ (1 - t) * dist x z ^ 2 + t * dist y z ^ 2 -
    t * (1 - t) * dist x y ^ 2

/-- Geodesic interpolation (clamps parameters outside the interval). -/
def interp (x y : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  Classical.epsilon (IsComparisonPoint x y (max 0 (min t 1)))

end

/-- CAT(0) comparison. No completeness hypothesis. -/
class CAT0 (X : Type*) [PseudoMetricSpace X] : Prop where
  comparison : ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 → ∃ p, IsComparisonPoint x y t p

section
variable {X : Type*} [Dist X] [Zero X]

/-- Pairing by polarization. -/
def pairing (x y : X) : ℝ := (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2

/-- `p` lies at the specified nonnegative radial parameter through `x`. -/
def IsRadialPoint (x : X) (r : ℝ) (p : X) : Prop :=
  dist p 0 = r * dist x 0 ∧ dist p x = |r - 1| * dist x 0

/-- Cone dilation. Interprets negative ratios as zero. -/
def dilate (r : ℝ) (x : X) : X :=
  letI : Nonempty X := ⟨x⟩
  Classical.epsilon (IsRadialPoint x (max r 0))

/-- Cone addition. Not associative in general. -/
def coneAdd (x y : X) : X :=
  dilate 2 (interp x y (1 / 2))

end

/-- CAT(0) cone: admits radial similarities of every positive ratio. Equivalently,
radial *contractions* are similarities, and radial segments extend arbitrarily far. -/
class CAT0Cone (X : Type*) [PseudoMetricSpace X] [Zero X] : Prop extends CAT0 X where
  similar : ∀ (x y : X) (t : ℝ), 0 ≤ t → t ≤ 1 →
    dist (interp 0 x t) (interp 0 y t) = t * dist x y
  radial : ∀ (x : X) (r : ℝ), 0 ≤ r → ∃ p, IsRadialPoint x r p

variable {X : Type*} [Dist X]

/-- Geodesically convex subset, defined using `interp`. -/
def GeoConvex (s : Set X) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 → interp x y t ∈ s

/-- Geodesically convex function (includes convexity of the set). -/
def GeoConvexOn (s : Set X) (f : X → ℝ) : Prop :=
  GeoConvex s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    f (interp x y t) ≤ (1 - t) * f x + t * f y

/-- Geodesically concave function (includes convexity of the set). -/
def GeoConcaveOn (s : Set X) (f : X → ℝ) : Prop :=
  GeoConvex s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    (1 - t) * f x + t * f y ≤ f (interp x y t)

/-- Geodesic convexity, extended values. Formulated via the epigraph so we need only
real arithmetic, and no properness hypothesis is implicit. -/
def EGeoConvex (f : X → EReal) : Prop :=
  ∀ ⦃x⦄ ⦃a : ℝ⦄, f x ≤ a → ∀ ⦃y⦄ ⦃b : ℝ⦄, f y ≤ b → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    f (interp x y t) ≤ ((1 - t) * a + t * b : ℝ)

/-- Geodesic concavity, extended values. -/
def EGeoConcave (f : X → EReal) : Prop :=
  ∀ ⦃x⦄ ⦃a : ℝ⦄, ↑a ≤ f x → ∀ ⦃y⦄ ⦃b : ℝ⦄, ↑b ≤ f y → ∀ ⦃t : ℝ⦄, 0 ≤ t → t ≤ 1 →
    ↑((1 - t) * a + t * b : ℝ) ≤ f (interp x y t)

end OAI.NumberTheory.Langlands
