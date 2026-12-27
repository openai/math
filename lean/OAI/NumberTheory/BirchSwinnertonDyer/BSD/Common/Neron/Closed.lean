module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Center
public import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Lifting closed points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron

open IsLocalRing

variable {R A : Type} [CommRing R] [CommRing A]

open Polynomial in
lemma lift_monic {f : R →+* A} (hf : Function.Surjective f)
    (p : A[X]) (hp : p.Monic) :
    ∃ q : R[X], q.Monic ∧ q.map f = p := by
  choose c hc using fun n => hf (p.coeff n)
  let q := X ^ p.natDegree + ∑ n ∈ Finset.range p.natDegree, monomial n (c n)
  have h n : q.coeff n = (if n = p.natDegree then 1 else 0) +
       (if n < p.natDegree then c n else 0) := by
    simp [q,coeff_X_pow,coeff_monomial]
  refine ⟨q,monic_of_natDegree_le_of_coeff_eq_one p.natDegree ?_ (by simp [h]),?_⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => by simp [h,hn.ne',hn.not_gt])
  · ext n
    rw [coeff_map,h]
    rcases lt_trichotomy n p.natDegree with e|e|e
    · simp [e,e.ne,hc]
    · subst n; rw [coeff_natDegree]; simp [hp.leadingCoeff]
    · simp [e.ne',e.not_gt,coeff_eq_zero_of_natDegree_lt e]

open AdicCompletion
open scoped TensorProduct

lemma finite_complete [IsNoetherianRing R] (I : Ideal R) [IsAdicComplete I R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  let e := TensorProduct.congr (ofAlgEquiv I).toLinearEquiv (LinearEquiv.refl R M)
  have h : (of I M : M → AdicCompletion I M) =
      ofTensorProductEquivOfFiniteNoetherian I M ∘ e ∘ (TensorProduct.lid R M).symm := by
    ext1 x
    unfold e
    rw [Function.comp_apply,Function.comp_apply,TensorProduct.lid_symm_apply,TensorProduct.congr_tmul]
    change _ = ofTensorProduct I M (ofAlgEquiv I 1 ⊗ₜ[R] x)
    rw [map_one,ofTensorProduct_tmul,one_smul]
  rw [← of_bijective_iff,h]
  exact (ofTensorProductEquivOfFiniteNoetherian I M).bijective.comp
    (e.bijective.comp (TensorProduct.lid R M).symm.bijective)

/-- Auxiliary finite cover. -/
structure Aux (R : Type) [CommRing R] [IsLocalRing R] where
  S : Type
  [comm : CommRing S]
  [algebra : Algebra R S]
  [loc : IsLocalRing S]
  [finite : Module.Finite R S]
  [free : Module.Free R S]
  [smooth : Algebra.Smooth R S]
  [ff : Module.FaithfullyFlat R S]
  [localMap : IsLocalHom (algebraMap R S)]

attribute [instance] Aux.comm Aux.algebra Aux.loc Aux.finite Aux.free Aux.smooth Aux.ff Aux.localMap

section

variable [IsLocalRing R] [PerfectField (ResidueField R)]

abbrev red (R A : Type) [CommRing R] [IsLocalRing R] [CommRing A] [Algebra R A] :=
  A ⧸ (maximalIdeal R).map (algebraMap R A)

variable (R) in
lemma lift_residue (k : Type) [Field k] [Algebra (ResidueField R) k] [Algebra R k]
    [IsScalarTower R (ResidueField R) k] [Module.Finite (ResidueField R) k] :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S),
      Module.Free R S ∧ Module.Finite R S ∧ Nonempty (red R S ≃ₐ[R] k) := by
  let b := Field.powerBasisOfFiniteOfSeparable (ResidueField R) k
  obtain ⟨q,hq,e⟩ := lift_monic (residue_surjective (R := R)) _ (minpoly.monic b.isIntegral_gen)
  let e' := AdjoinRoot.equiv' (q.map (residue R)) b (by rw [← e,AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self]) (by rw [e,minpoly.aeval])
  let v : red R (AdjoinRoot q) ≃ₐ[R] AdjoinRoot (q.map (residue R)) :=
    AdjoinRoot.quotEquivQuotMap q (maximalIdeal R)
  exact ⟨AdjoinRoot q,inferInstance,inferInstance,hq.free_adjoinRoot,
    hq.finite_adjoinRoot,⟨v.trans (e'.restrictScalars R)⟩⟩

variable [IsNoetherianRing R]

variable (R) in
lemma aux_residue (k : Type) [Field k] [Algebra (ResidueField R) k] [Algebra R k]
    [IsScalarTower R (ResidueField R) k] [Module.Finite (ResidueField R) k] :
    ∃ a : Aux R, (maximalIdeal R).map (algebraMap R a.S) = maximalIdeal a.S ∧
      Nonempty (red R a.S ≃ₐ[R] k) := by
  obtain ⟨S,_,_,_,_,⟨e⟩⟩ := lift_residue R k
  have hm : ((maximalIdeal R).map (algebraMap R S)).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact e.toRingEquiv.isField (Field.toIsField k)
  have : IsLocalRing S := IsLocalRing.of_unique_max_ideal ⟨_,hm,fun I hI =>
    (hm.eq_of_le hI.ne_top (Ideal.map_le_iff_le_comap.mpr
      (eq_maximalIdeal (inferInstance : (I.under R).IsMaximal)).ge)).symm⟩
  have : IsLocalHom (algebraMap R S) := by infer_instance
  have : Module.Finite (ResidueField R) (ResidueField S) := by infer_instance
  have : Algebra.FinitePresentation R S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.FormallyUnramified R S := .of_map_maximalIdeal (eq_maximalIdeal hm)
  have : Algebra.Etale R S := .of_formallyUnramified_of_flat
  exact ⟨⟨S⟩,eq_maximalIdeal hm,⟨e⟩⟩

variable [IsAdicComplete (maximalIdeal R) R] [Algebra R A]

/-- Lift a closed point over the special fibre. -/
lemma lift_closed [Algebra.Smooth R A] (q : Ideal A) [q.IsMaximal]
    (hq : maximalIdeal R ≤ q.under R) :
    ∃ (a : Aux R) (f : A →ₐ[R] a.S), center f = q := by
  let := Ideal.Quotient.field q
  let k := A ⧸ q
  let r : ResidueField R →+* k := Ideal.Quotient.lift _ (algebraMap R k) (fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hq hx))
  let := r.toAlgebra
  have : IsScalarTower R (ResidueField R) k := .of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType (ResidueField R) k := .of_restrictScalars_finiteType R _ _
  have := finite_of_finite_type_of_isJacobsonRing (ResidueField R) k
  obtain ⟨a,ha,⟨e⟩⟩ := aux_residue R k
  let I := (maximalIdeal R).map (algebraMap R a.S)
  have : IsAdicComplete I a.S := (IsAdicComplete.map_algebraMap_iff ..).mpr (finite_complete ..)
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (I := I)
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R q))
  refine ⟨a,f,?_⟩
  ext x
  change f x ∈ maximalIdeal a.S ↔ _
  rw [← ha,← Ideal.Quotient.eq_zero_iff_mem,← Ideal.Quotient.eq_zero_iff_mem]
  change ((Ideal.Quotient.mkₐ R I).comp f) x = 0 ↔ _
  rw [hf]
  exact (map_eq_zero_iff e.symm e.symm.injective)

end

variable [IsDomain R] [IsDiscreteValuationRing R] [Algebra R A]
    {B : Type} [CommRing B] [Algebra R B]

lemma IsCenter.of_finite (i : A →ₐ[R] B) (hi : i.toRingHom.Finite)
    {q : Ideal B} [q.IsPrime] (h : IsCenter R (q.comap i.toRingHom)) : IsCenter R q := by
  refine ⟨⟨inferInstance,(mem_comap i).mp h.1.2⟩,?_⟩
  rintro q' ⟨hp,hp'⟩ hle
  let := i.toRingHom.toAlgebra
  have : Module.Finite A B := hi
  have hge : q.under A ≤ q'.under A := h.2 ⟨inferInstance,(mem_comap i).mpr hp'⟩
    (Ideal.comap_mono hle)
  by_contra hn
  exact hge.not_gt (_root_.Ideal.IsIntegral.under_lt_under (hle.lt_of_not_ge hn))

variable [IsAdicComplete (maximalIdeal R) R] [PerfectField (ResidueField R)] [Algebra.Smooth R A]

lemma lift_special (q : Ideal A) [q.IsMaximal] (h : varpi R A ∈ q) :
    ∃ (a : Aux R) (f : A →ₐ[R] a.S), center f = q :=
  lift_closed q (Ideal.map_le_iff_le_comap.mp (by
    rw [map_maximalIdeal,Ideal.span_singleton_le_iff_mem]; exact h))

open PrimeSpectrum

/-- Lift at a point of an open meeting the special fibre. -/
lemma lift_open {U : Set (PrimeSpectrum A)} (ho : IsOpen U)
    (p : PrimeSpectrum A) (hp : p ∈ U) (hπ : varpi R A ∈ p.asIdeal) :
    ∃ (a : Aux R) (f : A →ₐ[R] a.S), (⟨center f,inferInstance⟩ : PrimeSpectrum A) ∈ U := by
  obtain ⟨s,hs⟩ := (isClosed_iff_zeroLocus _).mp ho.isClosed_compl
  obtain ⟨d,hd,hn⟩ := Set.not_subset.mp (show ¬ s ⊆ (p.asIdeal : Set A) from
    fun he => (show p ∈ Uᶜ from hs.symm ▸ he) hp)
  let C := Localization.Away d
  have : Algebra.Smooth R C := .comp R A C
  let T := Localization.AtPrime p.asIdeal
  let i : C →ₐ[A] T := awayLift (IsLocalization.map_units T (⟨d,hn⟩ : p.asIdeal.primeCompl))
  have hm : Ideal.span {varpi R C} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro hu
    have h := hu.map (i.restrictScalars R)
    rw [map_varpi,varpi_at_unit_iff] at h
    exact h hπ
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal _ hm
  obtain ⟨a,g,-⟩ := lift_special m (h (Ideal.mem_span_singleton_self _))
  refine ⟨a,g.comp (alg R A C),?_⟩
  rw [← Set.notMem_compl_iff,hs,mem_zeroLocus]
  exact fun he => he hd ((IsLocalization.Away.algebraMap_isUnit d).map g)

/-- In a finite cover, arrange goodness at all points over our
chosen center if all generic points of the special fibre upstairs are good. -/
lemma lift_good (i : A →ₐ[R] B) (hi : i.toRingHom.Finite)
    (hn : ¬ IsUnit (varpi R A))
    {U : Set (PrimeSpectrum B)} (ho : IsOpen U)
    (hc : ∀ q, IsCenter R q.asIdeal → q ∈ U) :
    ∃ (a : Aux R) (f : A →ₐ[R] a.S),
      ∀ q : PrimeSpectrum B, q.asIdeal.comap i.toRingHom = center f → q ∈ U := by
  let Z := comap i.toRingHom '' Uᶜ
  have hz : IsClosed Z := isClosedMap_comap_of_isIntegral i.toRingHom hi.to_isIntegral _ ho.isClosed_compl
  obtain ⟨⟨p,hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := Ideal.span {varpi R A})
    (Ideal.span_singleton_eq_top.not.mpr hn)
  change IsCenter R p at hp
  obtain ⟨a,f,hf⟩ := lift_open hz.isOpen_compl ⟨p,hp.prime⟩ (by
    rintro ⟨q,hq,e⟩
    exact hq (hc q (.of_finite i hi (by
      change IsCenter R (comap i.toRingHom q).asIdeal; rw [e]; exact hp)))) hp.contains
  exact ⟨a,f,fun q h => by by_contra hn; exact hf ⟨q,hn,PrimeSpectrum.ext h⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron
