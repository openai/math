module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Tuples enumerating fibers with multiplicity
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open Polynomial
open Module (finrank)
section
variable {K M V : Type} [Field K]
  [AddCommGroup M] [Module K M] [Module.Finite K M]
  [AddCommGroup V] [Module K V] [Module.Finite K V]

open LinearMap in
lemma char_exact {U : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
    (i : U →ₗ[K] M) (p : M →ₗ[K] V) (hi : Function.Injective i)
    (h : Function.Exact i p) (hp : Function.Surjective p)
    (u : Module.End K U) (f : Module.End K M) (v : Module.End K V)
    (hu : ∀ x, i (u x) = f (i x)) (hv : ∀ x, p (f x) = v (p x)) :
    f.charpoly = u.charpoly * v.charpoly := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨e,rfl,rfl⟩ := h.splitSurjectiveEquiv hi ⟨s, hs⟩
  have h1 (x) : e.conj f (x,0) = (u x, 0) := by
    simpa using congrArg e (hu x).symm
  have h2 (y) : (e (f (e.symm (0,y)))).2 = v y := by simpa using hv (e.symm (0,y))
  let a := Module.finBasis K U
  let b := Module.finBasis K V
  rw [← e.charpoly_conj f, ← charpoly_toMatrix _ (a.prod b),
    ← charpoly_toMatrix u a, ← charpoly_toMatrix v b,
    ← Matrix.charpoly_fromBlocks_zero₂₁ _
      (Matrix.of fun i j => a.repr (e.conj f (0,b j)).1 i)]
  congr 1
  ext (i|i) (j|j) <;> simp [toMatrix_apply, Module.Basis.prod_apply, h1, h2]
end

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
  {ι : Type} [Fintype ι]

/-- Enumeration of algebra points with multiplicity. -/
def Concert (x : ι → A →ₐ[K] K) : Prop :=
  ∀ a : A, (Algebra.lmul K A a).charpoly = ∏ i, (X - C (x i a))

section Existence
variable [IsAlgClosed K] {M : Type} [AddCommGroup M] [Module K M] [Module A M]
  [IsScalarTower K A M] [Module.Finite K M]

private lemma char_k (t : K) : (Algebra.lmul K K t).charpoly = X - C t := by
  rw [← LinearMap.charpoly_toMatrix _ (Module.Basis.singleton Unit K),
    Matrix.charpoly, Matrix.det_unique]
  simp [LinearMap.toMatrix_apply]

variable (K A M) in
lemma char_factors :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → A →ₐ[K] K),
      ∀ a, (Algebra.lsmul K K M a).charpoly = ∏ i, (X - C (x i a)) := by
  induction hn : finrank K M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    cases subsingleton_or_nontrivial M
    · refine ⟨Empty, inferInstance, Empty.elim, fun a => ?_⟩
      rw [Fintype.prod_empty]
      apply LinearMap.charpoly_monic _ |>.natDegree_eq_zero.mp
      rw [LinearMap.charpoly_natDegree]
      exact Module.finrank_zero_of_subsingleton
    have : Module.Finite A M := .of_restrictScalars_finite K A M
    obtain ⟨m, hm⟩ : ∃ m : Submodule A M, IsCoatom m := IsCoatomic.exists_coatom _
    obtain ⟨I,hI,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
      (isSimpleModule_iff_isCoatom.mpr hm)
    let f : A ⧸ I →ₐ[K] K := IsAlgClosed.lift
    let y := f.comp (Ideal.Quotient.mkₐ K I)
    let g := (e.restrictScalars K)
    let p := f.toLinearMap ∘ₗ g.toLinearMap ∘ₗ m.mkQ.restrictScalars K
    have hp : Function.Surjective p := by
      have hs : Function.Surjective f := fun t => ⟨_, f.commutes t⟩
      exact hs.comp (e.surjective.comp m.mkQ_surjective)
    have hf : Function.Injective f := by
      let := Ideal.Quotient.field I
      exact f.injective
    have ex : Function.Exact (m.restrictScalars K).subtype p := fun v => by
      change f (g (m.mkQ v)) = 0 ↔ _
      simp [map_eq_zero_iff _ hf]

    have hlt : finrank K m < n :=
      hn ▸ Submodule.finrank_lt (s := m.restrictScalars K) (by simpa using hm.1)
    have : Module.Finite K m := inferInstanceAs (Module.Finite K (m.restrictScalars K))
    obtain ⟨ι,hι,x,hx⟩ := ih _ hlt m rfl
    refine ⟨ι ⊕ Unit, inferInstance, Sum.elim x (fun _ => y), fun a => ?_⟩
    rw [char_exact _ _ (Submodule.subtype_injective _) ex hp
      (Algebra.lsmul K K m a) _ (Algebra.lmul K K (y a)) (fun _ => rfl),
      char_k, Fintype.prod_sum_type]
    · erw [hx]
      simp
    intro v
    change f (e (m.mkQ (a • v))) = y a * f (e (m.mkQ v))
    rw [map_smul, map_smul, Algebra.smul_def, map_mul]
    rfl

end Existence

variable {ι' : Type} [Fintype ι'] {x : ι → A →ₐ[K] K}

lemma Concert.card (h : Concert x) : Fintype.card ι = finrank K A := by
  have e := congrArg natDegree (h 0)
  rw [LinearMap.charpoly_natDegree, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)] at e
  simpa using e.symm

lemma Concert.reindex (h : Concert x) (e : ι' ≃ ι) : Concert (x ∘ e) :=
  fun a => (h a).trans (e.prod_comp (fun i => X - C (x i a))).symm

lemma concert [IsAlgClosed K] (hc : Fintype.card ι = finrank K A) :
    ∃ x : ι → A →ₐ[K] K, Concert x := by
  obtain ⟨ι',hι',y,hy⟩ := char_factors K A A
  have h : Concert y := hy
  exact ⟨_, h.reindex (Fintype.equivOfCardEq (hc.trans h.card.symm))⟩

private lemma fiber_count (y : ι → A →ₐ[K] K) (p : A →ₐ[K] K) (a : A)
    (e : ∀ i, y i a = p a → y i = p) :
    Nat.card {i // y i = p} =
      (∏ i, (X - C (y i a))).rootMultiplicity (p a) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [← count_roots]
  | @insert i s hi ih =>
    have : p a = y i a ↔ y i = p := ⟨fun h => e _ h.symm, fun h => by rw [h]⟩
    rw [Finset.sum_insert hi, ih, Finset.prod_insert hi,
      rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _)
        (Finset.prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _))),
      rootMultiplicity_X_sub_C]
    simp only [this]

private lemma focus (x : ι → A →ₐ[K] K) (p : A →ₐ[K] K) :
    ∃ a, ∀ i, x i a = p a → x i = p := by
  classical
  have this (i) : ∃ t, p t ≠ 0 ∧ (x i t = 0 ∨ x i = p) := by
    by_cases h : x i = p
    · exact ⟨1, by simp, Or.inr h⟩
    obtain ⟨t,ht⟩ : ∃ t, p t ≠ x i t := by by_contra! z; exact h (AlgHom.ext z).symm
    exact ⟨t - algebraMap K A (x i t), by simp [sub_eq_zero, ht], .inl (by simp)⟩
  choose t ht et using this
  refine ⟨∏ i, t i, fun i e => (et i).resolve_left ?_⟩
  rw [map_prod, map_prod] at e
  exact Finset.prod_ne_zero_iff.mp (e.symm ▸ Finset.prod_ne_zero_iff.mpr fun j _ => ht j)
    i (Finset.mem_univ i)

lemma Concert.unique (hx : Concert x) {y : ι' → A →ₐ[K] K} (hy : Concert y) :
    ∃ e : ι ≃ ι', ∀ i, y (e i) = x i := by
  classical
  have c (p) : Nat.card {i // x i = p} = Nat.card {j // y j = p} := by
    obtain ⟨a,ha⟩ := focus (Sum.elim x y) p
    rw [fiber_count x p a (fun i => ha (.inl i)), fiber_count y p a (fun i => ha (.inr i)),
      ← hx, ← hy]
  exact ⟨_, Equiv.ofFiberEquiv_map (fun p =>
    Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using c p))⟩

lemma Concert.surjective (h : Concert x) : Function.Surjective x := by
  intro p
  obtain ⟨a,ha⟩ := focus x p
  have t := congrArg p (Algebra.aeval_self_charpoly_lmul (R := K) a)
  rw [h, map_zero, map_prod, map_prod, Finset.prod_eq_zero_iff] at t
  obtain ⟨i,-,e⟩ := t
  refine ⟨i, ha i ?_⟩
  symm
  simpa [sub_eq_zero] using e

lemma Concert.slice [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B] [Module.Finite K B]
    (h : Concert x) (q : A →ₐ[K] B) (hq : Function.Surjective q)
    (P : ι → Prop) (follows : ∀ i (y : B →ₐ[K] K), x i = y.comp q → P i) :
    finrank K B ≤ Nat.card {i // P i} := by
  let I := RingHom.ker q
  have : Module.Finite K I := inferInstanceAs (Module.Finite K (I.restrictScalars K))
  obtain ⟨κ,hκ,y,hy⟩ := char_factors K A I
  obtain ⟨z,hz⟩ := concert (Fintype.card_fin (finrank K B))
  let z' := fun i => (z i).comp q
  have exact' : Function.Exact (I.restrictScalars K).subtype q.toLinearMap :=
    fun a => ⟨fun t => ⟨⟨a,t⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩
  have h' : Concert (Sum.elim y z') := fun a => by
    rw [char_exact _ _ (Submodule.subtype_injective _) exact' hq
      (Algebra.lsmul K K I a) _ (Algebra.lmul K B (q a)) (fun _ => rfl)
      (fun b => map_mul q a b), Fintype.prod_sum_type]
    erw [hy, hz]
    rfl
  obtain ⟨e,he⟩ := h'.unique h
  rw [← Nat.card_fin (finrank K B)]
  exact Nat.card_le_card_of_injective
    (fun i => ⟨e (.inr i), follows _ (z i) (he _)⟩)
    (fun _ _ h => Sum.inr.inj (e.injective (congrArg Subtype.val h)))

lemma char_specialize {R S B D : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra S D] [Module.Finite R B] [Module.Finite S D]
    [Module.Free R B] [Module.Free S D]
    (b : Module.Basis ι R B) (d : Module.Basis ι S D) (f : R →+* S) (g : B →+* D)
    (e : ∀ r, g (algebraMap R B r) = algebraMap S D (f r)) (hb : ∀ i, g (b i) = d i)
    (x : B) : (Algebra.lmul S D (g x)).charpoly =
      (Algebra.lmul R B x).charpoly.map f := by
  classical
  have rep (y : B) (i) : d.repr (g y) i = f (b.repr y i) := by
    have h := congrArg g (b.sum_repr y)
    simp_rw [map_sum, Algebra.smul_def, map_mul, hb, e, ← Algebra.smul_def] at h
    rw [← h]
    simp [Finsupp.single_apply]
  rw [← LinearMap.charpoly_toMatrix _ d, ← LinearMap.charpoly_toMatrix _ b,
    ← Matrix.charpoly_map]
  congr 1
  ext i j
  simpa [LinearMap.toMatrix_apply, hb] using rep (x * b j) i

end OAI.AlgebraicGeometry.Langlands.Affinoid
