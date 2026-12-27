module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Abstract complex automorphisms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

variable {K L R : Type}

open Cardinal

/-- The usual isomorphism of uncountable algebraically closed fields of
the same cardinality, with a prescribed restriction on a countable subring. -/
lemma exists_equiv_ext [CommRing R] [IsDomain R] [Countable R]
    [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* K) (g : R →+* L)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : K ≃+* L, ∀ x, σ (f x) = g x := by
  let := f.toAlgebra
  let := g.toAlgebra
  have : Module.IsTorsionFree R K := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : Module.IsTorsionFree R L := Module.isTorsionFree_iff_algebraMap_injective.mpr hg
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  obtain ⟨e⟩ : Nonempty (s ≃ t) := by
    rw [← Cardinal.eq,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs (by simp) hK,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
        (by simp) (hKL ▸ hK), hKL]
  let A := Algebra.adjoin R (Set.range (Subtype.val : s → K))
  let B := Algebra.adjoin R (Set.range (Subtype.val : t → L))
  let p : A ≃ₐ[R] B := hs.1.aevalEquiv.symm.trans <|
    (MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv
  have : IsAlgClosure A K := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv K L p.toRingEquiv, fun x => ?_⟩
  exact (IsAlgClosure.equivOfEquiv_algebraMap K L p.toRingEquiv
    (algebraMap R A x)).trans (congrArg (algebraMap B L) (p.commutes x))

lemma exists_complex_equiv_ext [CommRing R] [IsDomain R] [Countable R]
    (f g : R →+* ℂ) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x :=
  exists_equiv_ext (mk_complex.symm ▸ aleph0_lt_continuum) rfl f g hf hg

lemma qbar_countable : Countable (AlgebraicClosure ℚ) := by
  apply mk_le_aleph0_iff.mp
  simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ (AlgebraicClosure ℚ)

/-- Restriction of complex automorphisms along `qbarComplex`. -/
def autRat : (ℂ ≃+* ℂ) →* GalAbs ℚ :=
  let u : (ℂ ≃+* ℂ) →* Gal(ℂ/ℚ) :=
    { toFun σ := { σ with commutes' := fun x => map_ratCast σ x }
      map_one' := rfl
      map_mul' _ _ := rfl }
  (galRestrictHom qbarComplex).comp u

lemma qbarComplex_autRat (σ : ℂ ≃+* ℂ) (x : AlgebraicClosure ℚ) :
    qbarComplex (autRat σ x) = σ (qbarComplex x) := by
  let e : Gal(ℂ/ℚ) := { σ with commutes' := fun x => map_ratCast σ x }
  exact galRestrictHom_apply qbarComplex e x

lemma autRat_surjective : Function.Surjective autRat := by
  intro g
  have := qbar_countable
  obtain ⟨σ, h⟩ := exists_complex_equiv_ext qbarComplex.toRingHom
    (qbarComplex.comp g.toAlgHom).toRingHom (RingHom.injective _) (RingHom.injective _)
  refine ⟨σ, DFunLike.ext _ _ fun x => qbarComplex.injective ?_⟩
  exact (qbarComplex_autRat σ x).trans (h x)

lemma mem_range_algebraMap_algClosed {F E : Type*} [Field F] [IsAlgClosed F] [Field E]
    [Algebra F E] {x : E} (hx : IsAlgebraic F x) :
    x ∈ Set.range (algebraMap F E) := by
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E)] at h
  exact h

lemma mem_range_qbarComplex (x : ℂ) : x ∈ Set.range qbarComplex ↔ IsAlgebraic ℚ x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ((Algebra.IsIntegral.isIntegral y).map qbarComplex).isAlgebraic
  · intro h
    let := qbarComplex.toRingHom.toAlgebra
    exact mem_range_algebraMap_algClosed (h.tower_top (AlgebraicClosure ℚ))

open Polynomial in
lemma isAlgebraic_of_finite_orbit (x : ℂ)
    (h : (Set.range (fun σ : ℂ ≃+* ℂ => σ x)).Finite) : IsAlgebraic ℚ x := by
  by_contra hx
  rw [← mem_range_qbarComplex] at hx
  have : Countable ℚ[X] := mk_le_aleph0_iff.mp (cardinalMk_le_max.trans (by simp))
  have inj (z : ℂ) (hz : z ∉ Set.range qbarComplex) : Function.Injective (aeval (R := ℚ) z) :=
    transcendental_iff_injective.mp (mt (mem_range_qbarComplex _).mpr hz)
  have hi : Function.Injective (fun n : ℕ => x + n) := by intro m n; simp
  apply Set.infinite_range_of_injective hi
  apply h.subset
  rintro _ ⟨n,rfl⟩
  have hy : x + n ∉ Set.range qbarComplex := by
    rintro ⟨y, hy⟩
    exact hx ⟨y - n, by rw [map_sub, map_natCast, hy, add_sub_cancel_right]⟩
  obtain ⟨σ, hσ⟩ := exists_complex_equiv_ext (aeval (R := ℚ) x).toRingHom
    (aeval (x + n)).toRingHom (inj _ hx) (inj _ hy)
  exact ⟨σ, by simpa using hσ X⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
