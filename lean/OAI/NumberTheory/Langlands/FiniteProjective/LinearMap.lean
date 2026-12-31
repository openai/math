module

public import OAI.NumberTheory.Langlands.FiniteProjective
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.IsBCLinearMap

/-!
# Finite projectivity of linear maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

lemma FiniteProjective.linearMap (h : FiniteProjective R M) (h' : FiniteProjective R N) :
    FiniteProjective R (M →ₗ[R] N) := by
  obtain ⟨n, v, d, h⟩ := h.exists_dual_basis
  have hpi : FiniteProjective R (Fin n → N) := by
    have := h'.finite
    have := h'.projective
    exact ⟨inferInstance, Module.Projective.of_equiv DFinsupp.linearEquivFunOnFintype⟩
  refine hpi.retract (LinearMap.pi fun i => LinearMap.applyₗ (v i))
    (∑ i, LinearMap.smulRightₗ (d i) ∘ₗ LinearMap.proj i) (LinearMap.ext fun t => ?_)
  rw [LinearMap.comp_apply, LinearMap.sum_apply]
  exact dual_basis_linearMap h t

lemma FiniteProjective.dual (h : FiniteProjective R M) : FiniteProjective R (M →ₗ[R] R) :=
  h.linearMap (.of_instances ..)

end OAI.NumberTheory.Langlands
