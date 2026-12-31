module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.ScalarRestrict
import OAI.NumberTheory.Langlands.FRep.RestrictAdj

/-!
# Continuity under restriction of scalars
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

variable {k l : Type} {G : Type*} [Field k] [Field l] [Algebra k l]
  [FiniteDimensional k l] [Group G] {X : FRep l G}
  [TopologicalSpace k] [TopologicalSpace l] [TopologicalSpace G]

theorem IsContinuous.restrictScalars_of_functional (h : X.IsContinuous)
    (t : l →ₗ[k] k) (ht : t ≠ 0) (hc : Continuous t) :
    (X.restrictScalars k).IsContinuous := by
  intro x f
  obtain ⟨g, rfl⟩ := (X.restrictScalarsDualEquiv ht).surjective f
  exact hc.comp (h x g)

theorem IsContinuous.of_restrictScalars [IsTopologicalRing l]
    (h : (X.restrictScalars k).IsContinuous) (hc : Continuous (algebraMap k l)) :
    X.IsContinuous :=
  (h.baseChange hc).of_surjective _ (X.baseChangeCounit_surjective k)

variable (k) [IsTopologicalRing k] [IsModuleTopology k l]

theorem IsContinuous.restrictScalars (h : X.IsContinuous) :
    (X.restrictScalars k).IsContinuous := by
  obtain ⟨t, ht⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := l))
  exact h.restrictScalars_of_functional t (fun he => zero_ne_one (he ▸ ht))
    (IsModuleTopology.continuous_of_linearMap t)

variable (X)

theorem isContinuous_restrictScalars_iff [IsTopologicalRing l] :
    (X.restrictScalars k).IsContinuous ↔ X.IsContinuous := by
  have := IsModuleTopology.toContinuousSMul k l
  exact ⟨fun h => h.of_restrictScalars (IsModuleTopology.continuous_of_linearMap
    (Algebra.linearMap k l)), IsContinuous.restrictScalars k⟩

end OAI.NumberTheory.Langlands.FRep
