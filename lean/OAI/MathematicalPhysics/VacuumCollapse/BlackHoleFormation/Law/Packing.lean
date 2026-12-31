module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Packing dimension

For the interval spectrum in Paper VI. We use the standard definition via disjoint balls,
writing the threshold directly without introducing packing measure.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

@[expose] public section

universe u
variable {X : Type u} [PseudoMetricSpace X]

/-- Finite packing premeasure at exponent `d`: a uniform bound on the d-cost of
countable centered packings by disjoint balls, at some positive upper cutoff on radius. -/
def PackFinite (d : ℝ) (s : Set X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℝ≥0∞, M ≠ ∞ ∧
    ∀ (ι : Type u) [Countable ι] (x : ι → X) (r : ι → ℝ),
      (∀ i, x i ∈ s) → (∀ i, r i ∈ Ioc 0 δ) →
      Pairwise (fun i j => Disjoint (ball (x i) (r i)) (ball (x j) (r j))) →
      ∑' i, ENNReal.ofReal (r i) ^ d ≤ M

def PackCover (d : ℝ) (s : Set X) : Prop :=
  ∃ t : Set (Set X), t.Countable ∧ s ⊆ ⋃₀ t ∧ ∀ v ∈ t, PackFinite d v

/-- Packing dimension. This gives the usual critical exponent:
zero packing measure implies a countable cover with finite premeasures; conversely
such a cover implies zero packing measure at *every larger* exponent (by lowering
the radius cutoff independently on each piece). Normalization of radius cost,
or using closed instead of open balls, does not affect this exponent. -/
def dimP (s : Set X) : ℝ≥0∞ :=
  ⨅ (d : ℝ) (_ : 0 ≤ d ∧ PackCover d s), ENNReal.ofReal d

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
