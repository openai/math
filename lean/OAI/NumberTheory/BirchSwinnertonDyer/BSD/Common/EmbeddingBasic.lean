module

public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The tensor splitting indexed by embeddings

For `L` algebraically closed and `E/K` finite separable, we give `embeddingEquiv`, the canonical
isomorphism from `L ⊗[K] E` onto a product of copies of `L` indexed by embeddings. More
generally, `embeddingEquivOfCard` asks just that their number is the degree.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped TensorProduct

noncomputable section

namespace BSD.Common

open Function

variable (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]

/-- An algebra homomorphism to finitely many copies of a field that separates the coordinates
is surjective. -/
theorem surj_pi_of_separates {L R ι : Type*} [Field L] [CommRing R] [Algebra L R]
    [Finite ι] (f : R →ₐ[L] (ι → L))
    (h : ∀ i j, i ≠ j → ∃ x, f x i ≠ f x j) :
    Surjective f := by
  classical
  let := Fintype.ofFinite ι
  have hsep (i j : ι) : ∃ y, f y i = 1 ∧ (i ≠ j → f y j = 0) := by
    by_cases hij : i = j
    · exact ⟨1, by simp, fun h => (h hij).elim⟩
    obtain ⟨x, hx⟩ := h i j hij
    refine ⟨(f x i - f x j)⁻¹ • (x - algebraMap L R (f x j)), ?_, ?_⟩ <;>
      simp [Pi.algebraMap_apply, sub_ne_zero.mpr hx]
  choose g hg hg' using hsep
  intro v
  refine ⟨∑ i, v i • ∏ j, g i j, ?_⟩
  funext i
  simp only [map_sum, map_smul, map_prod, Finset.sum_apply, Pi.smul_apply, Finset.prod_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [hg]
  intro j _ hji
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun c => f (g j c) i) (hg' j i hji), smul_zero]

/-- Canonical map evaluating the second tensor factor through all embeddings. -/
def tensorEmbeddings : L ⊗[K] E →ₐ[L] ((E →ₐ[K] L) → L) :=
  AlgHom.pi (fun σ => AlgHom.liftEquiv K L E L σ)

@[simp] theorem tensorEmbeddings_tmul (x : L) (y : E) (σ : E →ₐ[K] L) :
    tensorEmbeddings K E L (x ⊗ₜ y) σ = x * σ y := rfl

variable [FiniteDimensional K E]

theorem tensorEmbeddings_surjective : Surjective (tensorEmbeddings K E L) := by
  apply surj_pi_of_separates
  intro i j hij
  have : ∃ y, i y ≠ j y := by
    by_contra! hn
    exact hij (AlgHom.ext hn)
  obtain ⟨y, hy⟩ := this
  exact ⟨1 ⊗ₜ y, by simpa⟩

/-- The tensor splitting holds if there are as many embeddings as the field extension degree. -/
def embeddingEquivOfCard (h : Nat.card (E →ₐ[K] L) = Module.finrank K E) :
    L ⊗[K] E ≃ₐ[L] ((E →ₐ[K] L) → L) :=
  AlgEquiv.ofBijective (tensorEmbeddings K E L) (by
    refine ⟨?_, tensorEmbeddings_surjective K E L⟩
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (tensorEmbeddings K E L).toLinearMap) ?_).mpr (tensorEmbeddings_surjective K E L)
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      h])

@[simp] theorem embeddingEquivOfCard_tmul (h) (x : L) (y : E) (σ : E →ₐ[K] L) :
    embeddingEquivOfCard K E L h (x ⊗ₜ y) σ = x * σ y := rfl

variable [Algebra.IsSeparable K E] [IsAlgClosed L]

/-- Tensor splitting of a finite separable extension over an algebraically closed field. -/
def embeddingEquiv : L ⊗[K] E ≃ₐ[L] ((E →ₐ[K] L) → L) :=
  embeddingEquivOfCard K E L (by rw [Nat.card_eq_fintype_card, AlgHom.card])

@[simp] theorem embeddingEquiv_tmul (x : L) (y : E) (σ : E →ₐ[K] L) :
    embeddingEquiv K E L (x ⊗ₜ y) σ = x * σ y := rfl

end BSD.Common

end
end OAI.NumberTheory.BirchSwinnertonDyer
