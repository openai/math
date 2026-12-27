module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.MoonModel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.Data.Finsupp.Encodable

/-!
# Working with models
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory Limits

namespace BSDSpec.Moon

variable {k : Type} [Field k] {U W : Scheme.{0}}
  {η : Spec (.of k) ⟶ U} {η' : Spec (.of k) ⟶ W}

lemma dominant_iff_generic (η : Spec (.of k) ⟶ U) (x : Spec (.of k)) :
    IsDominant η ↔ IsGenericPoint (η x) Set.univ := by
  rw [isDominant_iff, denseRange_iff_closure_range,
    show Set.range η = {η x} by
      ext z; exact ⟨by rintro ⟨y, rfl⟩; rw [Subsingleton.elim y x]; rfl,
        fun hz => ⟨x, hz.symm⟩⟩, isGenericPoint_def]

namespace NormalGeneric

lemma generic (h : NormalGeneric η) (x : Spec (.of k)) : IsGenericPoint (η x) Set.univ :=
  (dominant_iff_generic η x).mp h.dominant

lemma of_open (h : NormalGeneric η) (i : W ⟶ U) [IsOpenImmersion i] (comm : η' ≫ i = η) :
    NormalGeneric η' where
  integral := by
    have := h.integral
    have : Nonempty W := ⟨η' default⟩
    exact isIntegral_of_isOpenImmersion i
  dominant := by
    have : IsDominant (η' ≫ i) := comm.symm ▸ h.dominant
    exact IsDominant.of_comp_of_isOpenImmersion _ i
  stalk x := by
    have : IsIso ((η' ≫ i).stalkMap x) := comm.symm ▸ h.stalk x
    rw [Scheme.Hom.stalkMap_comp] at this
    exact (isIso_comp_left_iff (i.stalkMap (η' x)) _).mp this
  normal x := by
    have := h.normal (i x)
    exact IsIntegrallyClosed.of_equiv (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv

lemma exists_open (h : NormalGeneric η) (i : W ⟶ U) [IsOpenImmersion i] [Nonempty W] :
    ∃ η' : Spec (.of k) ⟶ W, η' ≫ i = η ∧ NormalGeneric η' := by
  have s : Set.range η ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    rw [(h.generic x).mem_open_set_iff i.isOpenEmbedding.isOpen_range, Set.univ_inter]
    exact Set.range_nonempty i
  exact ⟨IsOpenImmersion.lift i η s, by simp, h.of_open i (by simp)⟩

section

open StructureSheaf TopologicalSpace
open scoped nonZeroDivisors

variable (R : Type) [CommRing R] (k : Type) [Field k] [Algebra R k]

private lemma iso_square (S B : CommRingCat.{0}) [Algebra R S] [IsFractionRing R S]
    (f : S ⟶ B) (i : .of k ⟶ B) [IsIso i]
    (sq : CommRingCat.ofHom (algebraMap R S) ≫ f =
      CommRingCat.ofHom (algebraMap R k) ≫ i) :
    IsIso f ↔ IsFractionRing R k := by
  rw [← isIso_comp_right_iff _ (inv i), ConcreteCategory.isIso_iff_bijective]
  have h : (f ≫ inv i).hom.comp (algebraMap R S) = algebraMap R k := by
    change (CommRingCat.ofHom (algebraMap R S) ≫ f ≫ inv i).hom = _
    rw [← Category.assoc, sq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]; rfl
  constructor
  · intro b
    exact IsFractionRing.of_algEquiv
      (AlgEquiv.ofBijective ⟨(f ≫ inv i).hom, DFunLike.congr_fun h⟩ b)
  · intro b
    exact IsLocalization.bijective R⁰ _ h

private lemma toStalk_iso (x : PrimeSpectrum k) :
    IsIso (toStalk k x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have := IsLocalization.to_stalk k x
  exact Field.localization_map_bijective (M := x.asIdeal.primeCompl) (by simp)

private lemma stalk_fraction [IsDomain R]
    (x : Spec (.of k))
    (g : IsGenericPoint (Spec.map (CommRingCat.ofHom (algebraMap R k)) x) Set.univ) :
    IsIso ((Spec.map (CommRingCat.ofHom (algebraMap R k))).stalkMap x) ↔
      IsFractionRing R k := by
  have : IsIso (show CommRingCat.of k ⟶ (Spec (.of k)).presheaf.stalk x from toStalk k x) :=
    toStalk_iso k x
  let alg (p : Spec (.of R)) : Algebra R ((Spec (.of R)).presheaf.stalk p) :=
    (toStalk R p).hom.toAlgebra
  let := alg (Spec.map (CommRingCat.ofHom (algebraMap R k)) x)
  have hf (p : Spec (.of R)) (hp : IsGenericPoint p Set.univ) :
      letI := alg p
      IsFractionRing R ((Spec (.of R)).presheaf.stalk p) := by
    rw [hp.eq (genericPoint_spec _)]
    exact functionField_isFractionRing_of_affine (.of R)
  have := hf _ g
  exact iso_square R k _ _ _ (toStalk k x)
    (stalkMap_toStalk (CommRingCat.ofHom (algebraMap R k)) x)

lemma spec_iff :
    NormalGeneric (Spec.map (CommRingCat.ofHom (algebraMap R k))) ↔
      IsDomain R ∧ IsIntegrallyClosed R ∧ IsFractionRing R k := by
  constructor
  · intro h
    have d : IsDomain R := (affine_isIntegral_iff _).mp h.integral
    refine ⟨d, ?_, (stalk_fraction _ _ _ (h.generic default)).mp (h.stalk _)⟩
    apply IsIntegrallyClosed.of_localization_maximal
    intro p _ _
    have := h.normal ⟨p, inferInstance⟩
    exact IsIntegrallyClosed.of_equiv
      (Spec.stalkIso (.of R) ⟨p, inferInstance⟩).commRingCatIsoToRingEquiv
  · rintro ⟨d, c, a⟩
    have g (x : Spec (.of k)) :
        IsGenericPoint (Spec.map (CommRingCat.ofHom (algebraMap R k)) x) Set.univ := by
      convert! genericPoint_spec (Spec (.of R)) using 1
      rw [genericPoint_eq_bot_of_affine]
      have : x = (⊥ : PrimeSpectrum k) := Subsingleton.elim _ _
      rw [this]
      apply PrimeSpectrum.ext
      exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R k)
    refine ⟨inferInstance, (dominant_iff_generic _ default).mpr (g _),
      fun x => (stalk_fraction _ _ _ (g x)).mpr a, ?_⟩
    intro p
    change PrimeSpectrum R at p
    have : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
      isIntegrallyClosed_of_isLocalization _ _ (Ideal.primeCompl_le_nonZeroDivisors p.asIdeal)
    exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (.of R) p).symm.commRingCatIsoToRingEquiv

lemma spec [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R k] :
    NormalGeneric (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
  (spec_iff R k).mpr ⟨inferInstance, inferInstance, inferInstance⟩

end

lemma chart (h : NormalGeneric η) (R : Type) [CommRing R] [Nontrivial R]
    (i : Spec (.of R) ⟶ U) [IsOpenImmersion i] :
    ∃ _ : Algebra R k, Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ i = η ∧
      IsDomain R ∧ IsIntegrallyClosed R ∧ IsFractionRing R k := by
  obtain ⟨η', comm, h'⟩ := h.exists_open i
  obtain ⟨f, rfl⟩ := Spec.map_surjective η'
  let := f.hom.toAlgebra
  exact ⟨_, comm, (spec_iff R k).mp h'⟩

lemma exists_chart (h : NormalGeneric η) (x : U) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra R k)
      (i : Spec (.of R) ⟶ U), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ i = η ∧
      IsDomain R ∧ IsIntegrallyClosed R ∧ IsFractionRing R k := by
  obtain ⟨R, i, hi, hx⟩ : ∃ (R : CommRingCat.{0}) (i : Spec R ⟶ U),
      IsOpenImmersion i ∧ x ∈ Set.range i :=
    ⟨_, U.affineCover.f (U.affineCover.idx x),
      (inferInstance : IsOpenImmersion (U.affineCover.f _)), U.affineCover.covers x⟩
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨hx.choose⟩
  obtain ⟨a, w⟩ := h.chart R i
  exact ⟨_, _, a, i, hi, hx, w⟩

end NormalGeneric

namespace Model

lemma of_open (h : Model η) (i : W ⟶ U) [IsOpenImmersion i] (comm : η' ≫ i = η) :
    Model η' :=
  have := h.ft
  ⟨h.toNormalGeneric.of_open i comm, FiniteTypeZ.of_open i⟩

lemma exists_open (h : Model η) (i : W ⟶ U) [IsOpenImmersion i] [Nonempty W] :
    ∃ η' : Spec (.of k) ⟶ W, η' ≫ i = η ∧ Model η' := by
  obtain ⟨η', comm, _⟩ := h.toNormalGeneric.exists_open i
  exact ⟨η', comm, h.of_open i comm⟩

section

variable (R : Type) [CommRing R] (k : Type) [Field k] [Algebra R k]

lemma spec_iff :
    Model (Spec.map (CommRingCat.ofHom (algebraMap R k))) ↔
      IsDomain R ∧ IsIntegrallyClosed R ∧ IsFractionRing R k ∧ Algebra.FiniteType ℤ R := by
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := (NormalGeneric.spec_iff R k).mp h.toNormalGeneric
    exact ⟨a, b, c, (FiniteTypeZ.spec_iff _).mp h.ft⟩
  · rintro ⟨a, b, c, ft⟩
    exact ⟨NormalGeneric.spec R k, (FiniteTypeZ.spec_iff _).mpr ft⟩

lemma spec [IsDomain R] [IsIntegrallyClosed R] [IsFractionRing R k]
    [Algebra.FiniteType ℤ R] :
    Model (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
  (spec_iff R k).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end

lemma exists_chart (h : Model η) (x : U) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra R k)
      (i : Spec (.of R) ⟶ U), IsOpenImmersion i ∧ x ∈ Set.range i ∧
      Spec.map (CommRingCat.ofHom (algebraMap R k)) ≫ i = η ∧
      IsDomain R ∧ IsIntegrallyClosed R ∧ IsFractionRing R k ∧ Algebra.FiniteType ℤ R := by
  obtain ⟨R, _, _, i, hi, hx, w, _⟩ := h.toNormalGeneric.exists_chart x
  exact ⟨R, _, _, i, hi, hx, w, (spec_iff R k).mp (h.of_open i w)⟩

lemma countable (h : Model η) : Countable k := by
  obtain ⟨R, _, _, _, _, _, _, _, _, _, ft⟩ := h.exists_chart (η default)
  obtain ⟨n, _, q⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ft
  have : Countable (MvPolynomial (Fin n) ℤ) := AddMonoidAlgebra.coeff_injective.countable
  have := q.countable
  exact (IsLocalization.mk'_surjective (S := k) (nonZeroDivisors R)).countable

end Model

end BSDSpec.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
