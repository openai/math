module

public import OAI.NumberTheory.Langlands.FiniteProjective
public import OAI.NumberTheory.Langlands.IsBCTensor
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Finiteness.Prod

/-! # Constructors for finite projectivity -/

public section

namespace OAI.NumberTheory.Langlands.FiniteProjective

open TensorProduct

variable {R M N : Type} [CommRing R]
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

lemma of_instances (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] : FiniteProjective R M :=
  ⟨inferInstance, inferInstance⟩

lemma retract (h : FiniteProjective R M) (i : N →ₗ[R] M) (p : M →ₗ[R] N)
    (hp : p ∘ₗ i = LinearMap.id) : FiniteProjective R N := by
  obtain ⟨_, _⟩ := h
  exact ⟨.of_surjective p (fun x ↦ ⟨i x, DFunLike.congr_fun hp x⟩),
    .of_split i p hp⟩

lemma equiv (h : FiniteProjective R M) (e : M ≃ₗ[R] N) : FiniteProjective R N :=
  h.retract e.symm.toLinearMap e.toLinearMap (by ext; simp)

lemma prod (h : FiniteProjective R M) (h' : FiniteProjective R N) :
    FiniteProjective R (M × N) := by
  cases h
  cases h'
  exact of_instances ..

lemma tensor (h : FiniteProjective R M) (h' : FiniteProjective R N) :
    FiniteProjective R (M ⊗[R] N) := by
  cases h
  cases h'
  exact of_instances ..

lemma tensor_left (h : FiniteProjective R M) (S : Type) [CommRing S] [Algebra R S] :
    FiniteProjective S (S ⊗[R] M) := by
  cases h
  exact of_instances ..

lemma baseChange (h : FiniteProjective R M) {S N : Type} [CommRing S] {σ : R →+* S}
    [AddCommGroup N] [Module S N] {f : M →ₛₗ[σ] N} (hf : IsBC f) : FiniteProjective S N := by
  let := σ.toAlgebra
  exact (h.tensor_left S).equiv (IsBC.fromTensor (f := f) hf)

end OAI.NumberTheory.Langlands.FiniteProjective
