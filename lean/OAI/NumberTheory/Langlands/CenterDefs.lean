module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Centers in CAT(0) spaces: definitions

* `geoProj` nearest point
* `geoCenter` circumcenter
* `geoMean` weighted barycenter
* `coneWeightedSum` scaled barycenter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {X ι : Type*} [Dist X]

/-- Projection, characterized by the obtuse inequality. -/
structure IsGeoProj (s : Set X) (x p : X) : Prop where
  mem : p ∈ s
  obtuse : ∀ y ∈ s, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2

/-- Nearest point, for complete nonempty convex sets. -/
def geoProj (s : Set X) (x : X) : X :=
  letI : Nonempty X := ⟨x⟩
  Classical.epsilon (IsGeoProj s x)

/-- Circumcenter of a nonempty bounded set. -/
def geoCenter [Nonempty X] (s : Set X) : X :=
  Classical.epsilon fun c => ∀ (p : X) r, (∀ x ∈ s, dist p x ^ 2 ≤ r) →
    ∀ x ∈ s, dist c x ^ 2 + dist c p ^ 2 ≤ r

/-- Nonnegative weights of positive (not necessarily unit) total. -/
structure GeoWeights (s : Finset ι) (w : ι → ℝ) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  pos : 0 < ∑ i ∈ s, w i

/-- Weighted sum of squared distances. -/
def geoEnergy (s : Finset ι) (w : ι → ℝ) (x : ι → X) (p : X) :=
  ∑ i ∈ s, w i * dist p (x i) ^ 2

/-- Metric barycenter for valid weights, specified by the variance inequality. -/
structure IsGeoMean (s : Finset ι) (w : ι → ℝ) (x : ι → X) (b : X) : Prop where
  weights : GeoWeights s w
  variance : ∀ p, geoEnergy s w x b + (∑ i ∈ s, w i) * dist b p ^ 2 ≤ geoEnergy s w x p

/-- Weighted barycenter for nonnegative weights of positive total. -/
def geoMean [Nonempty X] (s : Finset ι) (w : ι → ℝ) (x : ι → X) : X :=
  Classical.epsilon (IsGeoMean s w x)

variable [Zero X]

/-- Scaled barycenter in a cone, specified by pairing inequalities.
Weights nonnegative; zero total allowed. -/
structure IsConeWeightedSum (s : Finset ι) (w : ι → ℝ) (x : ι → X) (b : X) : Prop where
  nonneg : ∀ i ∈ s, 0 ≤ w i
  pairing_le : ∀ p, ∑ i ∈ s, w i * pairing (x i) p ≤ pairing b p
  eq : ∑ i ∈ s, w i * pairing (x i) b = pairing b b

/-- Scaled barycenter in a cone for nonnegative weights. -/
def coneWeightedSum (s : Finset ι) (w : ι → ℝ) (x : ι → X) : X :=
  letI : Nonempty X := ⟨0⟩
  Classical.epsilon (IsConeWeightedSum s w x)

end OAI.NumberTheory.Langlands
