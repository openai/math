module

public import OAI.NumberTheory.Langlands.FiniteProjective

/-!
# Dual basis for finite projective modules
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma FiniteProjective.exists_split_fin (h : FiniteProjective R M) :
    ∃ (n : ℕ) (i : M →ₗ[R] Fin n → R) (p : (Fin n → R) →ₗ[R] M),
      p ∘ₗ i = LinearMap.id := by
  have := h.finite
  have := h.projective
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i, hi⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact ⟨n, i, p, hi⟩

lemma FiniteProjective.exists_dual_basis (h : FiniteProjective R M) :
    ∃ (n : ℕ) (v : Fin n → M) (d : Fin n → (M →ₗ[R] R)),
      ∀ m : M, ∑ i, d i m • v i = m := by
  obtain ⟨n, i, p, hp⟩ := h.exists_split_fin
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, fun j => p (b j), fun j => b.coord j ∘ₗ i, fun m => ?_⟩
  have hpi : p (i m) = m := DFunLike.congr_fun hp m
  change ∑ x, (b.repr (i m)) x • p (b x) = m
  simpa only [map_sum, map_smul, hpi] using congrArg p (b.sum_repr (i m))

end OAI.NumberTheory.Langlands
