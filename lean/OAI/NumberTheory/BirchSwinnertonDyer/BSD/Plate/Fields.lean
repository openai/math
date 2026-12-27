module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Conj
public import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Fixed algebraic numbers and abstract embeddings
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate


open Cardinal Function

abbrev Qbar := AlgebraicClosure ℚ

/-- Viewing an algebraic point as a complex point. -/
abbrev arch {R : Type*} [NonAssocSemiring R] (b : R →+* Qbar) : R →+* ℂ :=
  qbarComplex.toRingHom.comp b

theorem arch_apply {R : Type*} [NonAssocSemiring R] (b : R →+* Qbar) (x : R) :
    arch b x = qbarComplex (b x) := rfl

/-- Algebraic numbers. -/
abbrev alg := algebraicClosure ℚ ℂ

theorem mem_alg {x} : x ∈ alg ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff

theorem conj_mem_alg {x} (hx : x ∈ alg) : starRingEnd ℂ x ∈ alg :=
  (map_mem_algebraicClosure_iff (Complex.conjAe.toAlgHom.restrictScalars ℚ)).mpr hx

theorem qbarComplex_mem_alg (x : Qbar) : qbarComplex x ∈ alg :=
  (map_mem_algebraicClosure_iff qbarComplex).mpr
    (mem_algebraicClosure_iff.mpr (Algebra.IsAlgebraic.isAlgebraic _))

theorem mem_alg_iff {x} : x ∈ alg ↔ x ∈ Set.range qbarComplex := by
  constructor
  · intro hx
    let := qbarComplex.toRingHom.toAlgebra
    have : x ∈ algebraicClosure Qbar ℂ :=
      mem_algebraicClosure_iff'.mpr ((mem_algebraicClosure_iff'.mp hx).tower_top)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure Qbar ℂ)] at this
    exact IntermediateField.mem_bot.mp this
  · rintro ⟨y,rfl⟩
    exact qbarComplex_mem_alg y

/-- Equivalence of algebraic numbers. -/
def qbarAlg : Qbar ≃ₐ[ℚ] alg :=
  AlgEquiv.ofBijective (qbarComplex.codRestrict alg.toSubalgebra qbarComplex_mem_alg)
    ⟨(qbarComplex.codRestrict _ qbarComplex_mem_alg).injective, fun x => by
      obtain ⟨y,hy⟩ := mem_alg_iff.mp x.2
      exact ⟨y,Subtype.ext hy⟩⟩

theorem qbarAlg_apply (x : Qbar) : (qbarAlg x : ℂ) = qbarComplex x := rfl

theorem isAlgClosure_alg : IsAlgClosure ℚ alg := algebraicClosure.isAlgClosure ..

theorem isAlgClosure_Qbar : IsAlgClosure ℚ Qbar := inferInstance

theorem countable_Qbar : Countable Qbar := by
  apply mk_le_aleph0_iff.mp
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qbar

theorem countable_alg : Countable alg := by
  have := countable_Qbar
  exact qbarAlg.surjective.countable

/-! ## Automorphisms of ℂ -/

private theorem conj_equiv_aux
    {R K L : Type} [CommRing R] [IsDomain R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    [Algebra R K] [Algebra R L]
    [Module.IsTorsionFree R K] [Module.IsTorsionFree R L]
    (hk : #K = 𝔠) (hl : #L = 𝔠) :
    Nonempty (K ≃ₐ[R] L) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis R L
  replace hk := hk.trans (hl.symm)
  have : #s = #t := by
    rw [←IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
          (by simp) (by rw [hk,hl]; exact aleph0_lt_continuum),
        ←IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
          (by simp) (by rw [hl]; exact aleph0_lt_continuum)]
    exact hk
  obtain ⟨e⟩ := Cardinal.eq.mp this
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let p : A ≃ₐ[R] B :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv _ e).trans ht.1.aevalEquiv)
  have : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let σ := IsAlgClosure.equivOfEquiv K L p.toRingEquiv
  refine ⟨{ σ with commutes' := fun x => ?_ }⟩
  refine (DFunLike.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap K L p.toRingEquiv)
    (algebraMap R A x)).trans ?_
  exact congrArg (algebraMap B L) (p.commutes x)

private theorem conj_equiv_aux'
    {R K L : Type} [CommRing R] [IsDomain R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (hk : #K = 𝔠) (hl : #L = 𝔠)
    (f : R →+* K) (g : R →+* L) (hf : Injective f) (hg : Injective g) :
    ∃ σ : K ≃+* L, ∀ x, σ (f x) = g x := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  obtain ⟨σ⟩ := conj_equiv_aux (R := R) hk hl
  exact ⟨σ,σ.commutes⟩

/-- Two embeddings of a countable ring in ℂ are conjugate under `Aut(ℂ)`. -/
theorem complex_conjugate_embeddings
    {R : Type} [CommRing R] [IsDomain R] [Countable R]
    (f g : R →+* ℂ) (hf : Injective f) (hg : Injective g) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  conj_equiv_aux' mk_complex mk_complex f g hf hg

/-- Automorphisms fixing the algebraic numbers. -/
abbrev AlgAut := ℂ ≃ₐ[alg] ℂ

open Polynomial in
theorem alg_fixed {x} : x ∈ alg ↔ ∀ σ : AlgAut, σ x = x := by
  refine ⟨fun hx σ => σ.commutes ⟨x,hx⟩, fun h => ?_⟩
  by_contra hx
  have hy : x+1 ∉ alg := fun h ↦ hx (by simpa using alg.sub_mem h alg.one_mem)
  have inj {t} (ht : t ∉ alg) : Injective (aeval t : (↥alg)[X] →ₐ[↥alg] ℂ) :=
    transcendental_iff_injective.mp
      (Transcendental.algebraicClosure (mt mem_alg.mpr ht))
  have := countable_alg
  have : Countable ((↥alg)[X]) := mk_le_aleph0_iff.mp
    (cardinalMk_le_max.trans (by simp))
  obtain ⟨σ,hσ⟩ := complex_conjugate_embeddings (R := (↥alg)[X])
    (aeval x).toRingHom (aeval (x+1)).toRingHom (inj hx) (inj hy)
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hσ
  have fix : σ x = x := h
    { σ with commutes' := fun a => by simpa using hσ (C a) }
  simpa [fix] using hσ X

theorem extend_emb {R S : Type} [CommRing R] [IsDomain R] [Countable R] [Field S]
    (card : #S ≤ 𝔠) (g : R →+* S) (f : R →+* ℂ)
    (hg : Function.Injective g) (hf : Function.Injective f) :
    ∃ F : S →+* ℂ, ∀ x, F (g x) = f x := by
  let := g.toAlgebra
  let := f.toAlgebra
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  have : Module.IsTorsionFree R ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R S
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R ℂ
  have c := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _
    ht (by simp) (by simpa using aleph0_lt_continuum.{0})
  rw [mk_complex] at c
  obtain ⟨e⟩ : Nonempty (s ↪ t) := (mk_subtype_le _).trans (card.trans c.le)
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → S))
  let u := hs.1.aevalEquiv.symm.trans (ht.1.comp e e.injective).aevalEquiv
  let j : A →ₐ[R] ℂ := (Subalgebra.val _).comp u.toAlgHom
  let := j.toRingHom.toAlgebra
  have : Module.IsTorsionFree A ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (show Function.Injective j from Subtype.val_injective.comp u.injective)
  have : Algebra.IsAlgebraic A S := hs.isAlgebraic
  let F : S →ₐ[A] ℂ := IsAlgClosed.lift
  exact ⟨F.toRingHom, fun x ↦ (F.commutes (algebraMap R A x)).trans (j.commutes x)⟩

theorem padic_emb (p : ℕ) [Fact p.Prime] : Nonempty (ℚ_[p] →+* ℂ) := by
  have c : #ℚ_[p] ≤ 𝔠 := calc
    _ ≤ #(PadicSeq p) := mk_le_of_surjective
      (show Function.Surjective Padic.mk from Quotient.mk_surjective)
    _ ≤ #(ℕ → ℚ) := mk_subtype_le _
    _ = 𝔠 := by simp
  obtain ⟨f, _⟩ := extend_emb c (Rat.castHom _) (Rat.castHom _)
    (RingHom.injective _) (RingHom.injective _)
  exact ⟨f⟩

/-- A fixed abstract embedding. -/
def dy : ℚ_[2] →+* ℂ := (padic_emb 2).some

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
