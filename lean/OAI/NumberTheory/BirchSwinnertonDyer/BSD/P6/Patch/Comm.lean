module

public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.GroupTheory.Commutator.Basic

/-!
Kernels contain the closed commutator for continuous maps to commutative monoids.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open scoped commutatorElement

lemma closedComm_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : Type*} [CommMonoid R] [TopologicalSpace R] [T2Space R]
    {d : G →* R} (hc : Continuous d) :
    (commutator G).topologicalClosure ≤ d.ker := by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr ?_)
    (isClosed_eq hc continuous_const)
  intro g _ h _
  have q : d.toHomUnits ⁅g,h⁆ = 1 := by
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm ..
  exact congrArg Units.val q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
