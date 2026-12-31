module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# Second countability of one-point compactifications

The one-point compactification of a finite-dimensional Hausdorff real
topological vector space is homeomorphic to a Euclidean sphere.
-/

public section

namespace OAI.Geometry

theorem secondCountableTopology_onePoint (V : Type*) [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] : SecondCountableTopology (OnePoint V) :=
  (onePointEquivSphereOfFinrankEq (V := V) (Fintype.card_fin _).symm).secondCountableTopology

end OAI.Geometry
