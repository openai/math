module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.Packing
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Interval spectrum

Definitions used to state the realization and dimension results of VI
for prescribed cluster intervals.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology ENNReal

/-- Cluster set at infinity. -/
def acc {X : Type*} [Preorder X] (f : X → ℝ) : Set ℝ := {l | MapClusterPt l atTop f}

/-- Dimension profile in one active coordinate.
On the plane the spectrum uses this curve shifted up by 1. -/
structure Profile where
  lo : ℝ
  hi : ℝ
  curve : ℝ → ℝ

namespace Profile

variable (P : Profile)

/-- The range of possible limits. -/
def band := Icc P.lo P.hi

/-- Regularity and shape, with specified center (peak).
Nondegeneracy stated as exhibiting quadratic drop; by analyticity
equivalently the second derivative is strictly negative. -/
structure Good (center : ℝ) : Prop where
  center_mem : center ∈ Ioo P.lo P.hi
  range : MapsTo P.curve P.band (Icc 0 1)
  continuous : ContinuousOn P.curve P.band
  analytic : AnalyticOnNhd ℝ P.curve (Ioo P.lo P.hi)
  peak : P.curve center = 1
  rises : StrictMonoOn P.curve (Icc P.lo center)
  falls : StrictAntiOn P.curve (Icc center P.hi)
  drop : ∃ c > 0, ∀ᶠ x in 𝓝 center, P.curve x + c * (x - center)^2 ≤ 1

/-- Allowed cluster sets: nonempty closed intervals in the band,
including singletons. -/
def allowed (V : Set ℝ) : Prop :=
  V.Nonempty ∧ IsCompact V ∧ IsPreconnected V ∧ V ⊆ P.band

/-- Spectrum level for Hausdorff dimension: supremum of minima.
The infimum along each interval is a minimum for a good profile. -/
def haus (shift : ℝ) (A : Set (Set ℝ)) :=
  ⨆ V ∈ A, ⨅ x ∈ V, ENNReal.ofReal (shift + P.curve x)

/-- Spectrum level for packing dimension: supremum of maxima. -/
def pack (shift : ℝ) (A : Set (Set ℝ)) :=
  ⨆ V ∈ A, ⨆ x ∈ V, ENNReal.ofReal (shift + P.curve x)

/-- Realization and dimensions on a set U; K associates to a parameter
its cluster set. -/
def Sizes {X : Type*} [MetricSpace X] (shift : ℝ) (U : Set X) (K : X → Set ℝ) : Prop :=
  ∀ A : Set (Set ℝ), A.Nonempty → (∀ V ∈ A, P.allowed V) →
    {x ∈ U | K x ∈ A}.Nonempty ∧
    dimH {x ∈ U | K x ∈ A} = P.haus shift A ∧
    dimP {x ∈ U | K x ∈ A} = P.pack shift A

local notation "Y" => Fin 2 → ℝ

/-- Scalar Lipschitz coordinate through which the assignment of
cluster sets factors. -/
def Label (K : Y → Set ℝ) (U : Set Y) (f : Y → ℝ) : Prop :=
  IsOpen U ∧ (∃ L, LipschitzOnWith L f U) ∧
    ∀ y ∈ U, ∀ z ∈ U, f y = f z → K y = K z

/-- Interval spectrum on an open set of the parameter plane.

The residual assertion uses ambient residual restricted to D, equivalent
here to relative residual. The last clause asserts the (one less)
spectrum on transverse arcs. We admit any arcs on which a label
(e.g. the active coordinate of a cost box) is bi-Lipschitz, and
there is always a local label with a nonempty open cone of transversality:
bi-Lipschitz bounds for secants in the cone, thus covering in
particular sufficiently short smooth transversals in that cone.
-/
structure Spectrum (D : Set Y) (K : Y → Set ℝ) : Prop where
  within (y) : y ∈ D → P.allowed (K y)
  full : ∀ᶠ y in residual Y, y ∈ D → K y = P.band
  sizes (U) : U ⊆ D → IsOpen U → U.Nonempty → P.Sizes 1 U K
  cone (x) : x ∈ D →
    ∃ U ⊆ D, x ∈ U ∧ ∃ f, Label K U f ∧ ∃ C : Set Y,
      IsOpen C ∧ C.Nonempty ∧ 0 ∉ C ∧ (∀ v ∈ C, ∀ r : ℝ, r ≠ 0 → r • v ∈ C) ∧
      ∃ A : NNReal, ∀ y ∈ U, ∀ z ∈ U, y - z ∈ C → dist y z ≤ (A : ℝ) * dist (f y) (f z)
  arcs (U f) : U ⊆ D → Label K U f →
    ∀ (γ : ℝ → Y) (I : Set ℝ), IsOpen I → I.Nonempty → MapsTo γ I U →
      ContinuousOn γ I → InjOn γ I →
      (∃ A : NNReal, ∀ y ∈ γ '' I, ∀ z ∈ γ '' I, dist y z ≤ (A : ℝ) * dist (f y) (f z)) →
      P.Sizes 0 (γ '' I) K

/-- Scaling by a positive factor. -/
def scale (a : ℝ) : Profile :=
  ⟨a * P.lo, a * P.hi, fun x => P.curve (x / a)⟩

/-- Changing from x to a/x for a positive profile band. -/
def reciprocal (a : ℝ) : Profile :=
  ⟨a / P.hi, a / P.lo, fun x => P.curve (a / x)⟩

/-- Numerical location and width at order `j`. -/
def Rated (j : ℕ) (c : ℝ) : Prop :=
  100 * (j : ℝ) < P.lo ∧ P.hi < 2000 * j ∧ c * j ≤ P.hi - P.lo

end Profile

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
