module

public import Mathlib.FieldTheory.IsAlgClosed.Classification

@[expose] public noncomputable section

namespace OAI.FieldTheory.IsAlgClosed

open Algebra Cardinal MvPolynomial

section

variable {R K L : Type*} [CommRing R] [Field K] [Field L] [Algebra R K] [Algebra R L]
  [_root_.IsAlgClosed K] [_root_.IsAlgClosed L]
  {ι κ : Type*} (v : ι → K) (w : κ → L) (e : ι ≃ κ)
  (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)

/-- The classification isomorphism commutes with the given maps from `R`. -/
theorem equivOfTranscendenceBasis_algebraMap (x : R) :
    IsAlgClosed.equivOfTranscendenceBasis v w e hv hw (algebraMap R K x) =
      algebraMap R L x := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let a := hv.1.aevalEquiv.symm.trans
    ((MvPolynomial.renameEquiv R e).trans hw.1.aevalEquiv)
  have h := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap K L a.toRingEquiv)
    (algebraMap R _ x)
  exact h.trans (congrArg Subtype.val (a.commutes x))

/-- Extend the identification of two transcendence bases to an algebra
equivalence of the ambient algebraically closed fields. -/
def algEquivOfTranscendenceBasis : K ≃ₐ[R] L where
  toRingEquiv := IsAlgClosed.equivOfTranscendenceBasis v w e hv hw
  commutes' := equivOfTranscendenceBasis_algebraMap v w e hv hw

/-- On the given basis, the algebra equivalence is the prescribed bijection. -/
@[simp] theorem algEquivOfTranscendenceBasis_apply (i : ι) :
    algEquivOfTranscendenceBasis v w e hv hw (v i) = w (e i) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis w hw
  let a := hv.1.aevalEquiv.symm.trans ((renameEquiv R e).trans hw.1.aevalEquiv)
  have h := RingHom.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap K L a.toRingEquiv)
    (hv.1.aevalEquiv (X i))
  change algEquivOfTranscendenceBasis v w e hv hw
      (algebraMap _ K (hv.1.aevalEquiv (X i))) =
    algebraMap _ L (hw.1.aevalEquiv (rename e
      (hv.1.aevalEquiv.symm (hv.1.aevalEquiv (X i))))) at h
  simpa only [AlgEquiv.symm_apply_apply, rename_X, AlgebraicIndependent.algebraMap_aevalEquiv,
    aeval_X] using h

end

universe u

/-- If two algebraically closed fields have the same transcendence degree over
`F`, an identification of subalgebras of finite transcendence degree over
`F` extends to an `F`-algebra equivalence of the fields. -/
theorem exists_algEquiv_of_trdeg_eq {F : Type*} {R L M : Type u}
    [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    [Field L] [_root_.IsAlgClosed L] [Algebra F L]
    [Field M] [_root_.IsAlgClosed M] [Algebra F M]
    (h : Algebra.trdeg F R < ℵ₀) (h' : Algebra.trdeg F L = Algebra.trdeg F M)
    (i : R →ₐ[F] L) (j : R →ₐ[F] M) (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ g : L ≃ₐ[F] M, ∀ x, g (i x) = j x := by
  let := i.toRingHom.toAlgebra
  let := j.toRingHom.toAlgebra
  let := (faithfulSMul_iff_algebraMap_injective R L).mpr hi
  let := (faithfulSMul_iff_algebraMap_injective R M).mpr hj
  have : IsScalarTower F R L := .of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower F R M := .of_algebraMap_eq fun x => (j.commutes x).symm
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R L
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R M
  obtain ⟨e⟩ : Nonempty (s ≃ t) := Cardinal.eq.mp (Cardinal.eq_of_add_eq_add_left
    (by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, trdeg_add_eq, trdeg_add_eq, h']) h)
  let a := algEquivOfTranscendenceBasis _ _ e hs ht
  exact ⟨a.restrictScalars F, a.commutes⟩

/-- Any two embeddings of an algebraic extension into an algebraically
closed field are conjugate by an automorphism over the base field. -/
theorem exists_algEquiv_of_isAlgebraic {F : Type*} {E Ω : Type u} [Field F] [Field E]
    [Field Ω] [_root_.IsAlgClosed Ω] [Algebra F E] [Algebra F Ω] [Algebra.IsAlgebraic F E]
    (i j : E →ₐ[F] Ω) : ∃ g : Ω ≃ₐ[F] Ω, ∀ x, g (i x) = j x :=
  exists_algEquiv_of_trdeg_eq (by rw [trdeg_eq_zero]; exact aleph0_pos)
    rfl i j i.injective j.injective

end OAI.FieldTheory.IsAlgClosed
