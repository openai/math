module
public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finite locally free modules of constant rank

A convenient predicate and core API used in the geometry. Not a typeclass.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD.AG

/-- Finite locally free of constant rank `n`. -/
structure FLF (R : Type*) (M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (n : ℕ) : Prop where
  finite : Module.Finite R M
  projective : Module.Projective R M
  rank (p : PrimeSpectrum R) : Module.rankAtStalk M p = n

namespace FLF

open scoped TensorProduct

variable {R : Type*} [CommRing R] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {m n : ℕ}

theorem flat (h : FLF R M m) : Module.Flat R M := by
  have := h.projective
  infer_instance

theorem equiv (h : FLF R M m) (e : M ≃ₗ[R] N) : FLF R N m := by
  have := h.finite
  have := h.projective
  refine ⟨Module.Finite.equiv e, Module.Projective.of_equiv e, fun p => ?_⟩
  rw [← Module.rankAtStalk_eq_of_equiv e]
  exact h.rank p

theorem uniq [Nontrivial R] (h : FLF R M m) (h' : FLF R M n) : m = n :=
  let p : PrimeSpectrum R := Classical.ofNonempty
  (h.rank p).symm.trans (h'.rank p)

theorem of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι R M) :
    FLF R M (Nat.card ι) := by
  have := Module.Free.of_basis b
  refine ⟨Module.Finite.of_basis b, inferInstance, fun p => ?_⟩
  have := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_nat_card_basis b]
  rfl

theorem of_fin_basis (b : Module.Basis (Fin m) R M) : FLF R M m :=
  (Nat.card_fin m ▸ of_basis b)

theorem self (R : Type*) [CommRing R] : FLF R R 1 :=
  of_fin_basis (Module.Basis.singleton _ R)

theorem zero [Subsingleton M] : FLF R M 0 :=
  of_fin_basis (Module.Basis.empty M)

theorem subsingleton (h : FLF R M 0) : Subsingleton M := by
  have := h.finite
  have := h.flat
  exact Module.rankAtStalk_eq_zero_iff_subsingleton.mp (funext h.rank)

theorem finrank_of_free [Nontrivial R] [Module.Free R M] (h : FLF R M m) :
    Module.finrank R M = m := by
  have hp := h.rank Classical.ofNonempty
  rw [Module.rankAtStalk_eq_finrank_of_free] at hp
  exact hp

theorem free [IsLocalRing R] (h : FLF R M m) : Module.Free R M := by
  have := h.finite
  have := h.flat
  exact Module.free_of_flat_of_isLocalRing

theorem finrank [IsLocalRing R] (h : FLF R M m) : Module.finrank R M = m := by
  have := h.free
  exact h.finrank_of_free

/-- A choice of basis over a local ring. -/
noncomputable def basis [IsLocalRing R] (h : FLF R M m) : Module.Basis (Fin m) R M :=
  letI := h.free
  letI := h.finite
  Module.finBasisOfFinrankEq R M h.finrank

theorem prod (h : FLF R M m) (h' : FLF R N n) : FLF R (M × N) (m + n) := by
  have := h.finite
  have := h'.finite
  have := h.projective
  have := h'.projective
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  rw [Module.rankAtStalk_prod, Pi.add_apply, h.rank, h'.rank]

theorem tensorProduct (h : FLF R M m) (h' : FLF R N n) : FLF R (M ⊗[R] N) (m * n) := by
  have := h.finite
  have := h'.finite
  have := h.projective
  have := h'.projective
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  rw [Module.rankAtStalk_tensorProduct, Pi.mul_apply, h.rank, h'.rank]

theorem baseChange (h : FLF R M m) (S : Type*) [CommRing S] [Algebra R S] :
    FLF S (S ⊗[R] M) m := by
  have := h.finite
  have := h.projective
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  rw [Module.rankAtStalk_baseChange, h.rank]

theorem isBaseChange (h : FLF R M m) {S : Type*} [CommRing S] [Algebra R S]
    [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) :
    FLF S N m :=
  (h.baseChange S).equiv hf.equiv

theorem bijective (h : FLF R M m) (h' : FLF R N m) {f : M →ₗ[R] N}
    (hf : Function.Surjective f) : Function.Bijective f := by
  have := h.finite
  have := h'.finite
  have := h.flat
  have := h'.flat
  exact Module.bijective_of_surjective_of_rankAtStalk_eq hf fun _ _ =>
    (h.rank _).trans (h'.rank _).symm

theorem pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    {d : ι → ℕ} (h : ∀ i, FLF R (X i) (d i)) : FLF R (∀ i, X i) (∑ i, d i) := by
  have := fun i => (h i).finite
  have := fun i => (h i).projective
  refine ⟨inferInstance, Module.Projective.of_equiv (DirectSum.linearEquivFunOnFintype R ι X),
    fun p => ?_⟩
  rw [Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => (h i).rank p

end FLF
end OAI.NumberTheory.BSD.AG
