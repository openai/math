module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Affine
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineSpace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SemiMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spread
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.DedekindDomain.Dvr

/-!
# Tools for affine modular curves

* Finite-group invariants and criterion for affine-line covering.
* Smoothness of Dedekind domain over perfect field (adapted from
  `OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.Regular`).
* Extension from fraction field to Dedekind domain (proper target).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD.Common
open BSD.Common.Sch

namespace BSD.P6.Esis.Y

section
open IsLocalRing Polynomial

variable {K : Type} [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]


private lemma exists_global_uniformizer [IsDomain A] (m : Ideal A) [m.IsPrime]
    [IsDiscreteValuationRing (Localization.AtPrime m)] :
    ∃ t : A, Irreducible (algebraMap A (Localization.AtPrime m) t) := by
  obtain ⟨u,hu⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime m)
  obtain ⟨⟨t,d⟩,e⟩ := IsLocalization.surj m.primeCompl u
  exact ⟨t, e ▸ (irreducible_mul_isUnit (IsLocalization.map_units _ d)).mpr hu⟩

omit [PerfectField K] in
private lemma transcendental_of_nonunit [IsDomain A] {t : A} (ht : t ≠ 0)
    (hn : ¬ IsUnit t) : Transcendental K t := by
  intro h
  exact hn (h.isIntegral.isUnit ht)

private lemma unramified_of_uniformizer (R : Type) [CommRing R] [Algebra K R]
    [Algebra R A] [IsScalarTower K R A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (t : R)
    (ht : maximalIdeal (Localization.AtPrime m) =
      Ideal.span {algebraMap R (Localization.AtPrime m) t}) :
    Algebra.IsUnramifiedAt R m := by
  have := Algebra.FiniteType.of_restrictScalars_finiteType K R A
  have : Algebra.FiniteType K m.ResidueField := .trans (S := A) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing K m.ResidueField

  let := Localization.AtPrime.algebraOfLiesOver (m.under R) m
  rw [Algebra.isUnramifiedAt_iff_map_eq (p := m.under R)]
  refine ⟨Algebra.isSeparable_tower_top_of_isSeparable K _ _, ?_⟩
  have iff (x : R) : algebraMap R (Localization.AtPrime m) x ∈ maximalIdeal _ ↔ x ∈ m.under R := by
    rw [IsScalarTower.algebraMap_apply R A _,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ m]
    rfl
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun x h => (iff x).mpr h) ?_
  rw [ht, Ideal.span_singleton_le_iff_mem]
  exact Ideal.mem_map_of_mem _ ((iff t).mp (ht ▸ Ideal.mem_span_singleton_self _))


private lemma standard_poly (B : Type) [CommRing B] :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap B B[X]) := by
  let e := MvPolynomial.uniqueAlgEquiv B Unit
  have h : RingHom.IsStandardSmoothOfRelativeDimension 1
      (algebraMap B (MvPolynomial Unit B)) := by
    simpa using AffineSpace.standard_C (R := B) (ι := Unit)
  rw [← e.toAlgHom.comp_algebraMap]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.1 _ e.toRingEquiv h

lemma smooth_of_dvr_aux (K A : Type) [Field K] [PerfectField K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsDiscreteValuationRing (Localization.AtPrime m)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (algebraMap K A) := by
  rw [RingHom.locally_iff_span_eq_top]
  by_contra hc
  obtain ⟨m,hm,hm'⟩ := Ideal.exists_le_maximal _ hc
  have := h m
  obtain ⟨t,ht⟩ := exists_global_uniformizer m
  let : Algebra K[X] A := (aeval t).toAlgebra
  have : IsScalarTower K K[X] A := IsScalarTower.of_algebraMap_eq' (aeval t).comp_algebraMap.symm
  have : Algebra.FinitePresentation K[X] A := Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K K[X] A)
  have : Module.IsTorsionFree K[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (transcendental_iff_injective.mp (transcendental_of_nonunit (t := t) (ne_zero_of_map ht.ne_zero)
      fun u => ht.not_isUnit (u.map _)))

  have : Algebra.IsUnramifiedAt K[X] m := by
    apply unramified_of_uniformizer (K := K) _ m X
    rw [IsScalarTower.algebraMap_apply _ A _, show algebraMap K[X] A X = t from aeval_X _]
    exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp ht
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := K[X]) m
  obtain ⟨f,hf,he⟩ := Algebra.exists_etale_of_isEtaleAt (R := K[X]) m
  rw [Ideal.span_le] at hm'
  apply hf
  apply hm'
  rw [_root_.Set.mem_ofPred, IsScalarTower.algebraMap_eq K K[X] A, ← RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq]
  exact (RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.mp
    (RingHom.etale_algebraMap.mpr he)).comp (standard_poly K)



private lemma dvr [IsDedekindDomain A] (h : ¬ IsField A)
    (m : Ideal A) [m.IsMaximal] :
    IsDiscreteValuationRing (Localization.AtPrime m) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A
    (Ring.ne_bot_of_isMaximal_of_not_isField (M := m) inferInstance h) _

/-- A Dedekind variety over a perfect field is a smooth curve (if positive-dimensional). -/
public lemma smooth_spec (K A : Type) [Field K] [PerfectField K] [CommRing A]
    [IsDedekindDomain A] [Algebra K A] [Algebra.FiniteType K A] (h : ¬ IsField A) :
    SmoothOfRelativeDimension 1 (Sch.spec (algebraMap K A)).scheme.hom := by
  refine (prop_model_iff _ (specModel _) _).mp ?_
  change SmoothOfRelativeDimension 1 (spMap _)
  exact HasRingHomProperty.Spec_iff.mpr (smooth_of_dvr_aux _ _ (dvr h))

end

section

open BasicLoc
variable {A F : Type} [CommRing A] [IsDedekindDomain A]
  (X : Sch A) [IsProper X.scheme.hom] [Field F] [Algebra A F] [IsFractionRing A F]

omit [IsDedekindDomain A] in
private lemma through_localization (M : Submonoid A) (h : ∀ x : M, x.val ≠ 0)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization M S] :
    ∃ g : S →+* F, g.comp (algebraMap A S) = algebraMap A F := by
  refine ⟨IsLocalization.lift (fun x : M => IsUnit.mk0 _ ?_),
    RingHom.ext (IsLocalization.lift_eq _)⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr (h x)

private lemma local_lift (h : ¬ IsField A) (x : X.pts F)
    (p : PrimeSpectrum A) :
    ∃ t : A, t ∉ p.asIdeal ∧ ∃ y : X.pt (loc t),
      ∀ g : Localization.Away t →+* F, ∀ e : g.comp (loc t) = algebraMap A F,
        X.map g e y = x := by
  obtain ⟨m,_,hm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  have := dvr h m
  let S := Localization.AtPrime m
  obtain ⟨g,hg⟩ := through_localization (F := F) m.primeCompl
    (fun a ha => a.property (ha ▸ m.zero_mem)) S
  let : Algebra S F := g.toAlgebra
  have : IsScalarTower A S F := .of_algebraMap_eq' hg.symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization m.primeCompl S F
  obtain ⟨y,hy⟩ := X.map_surjective_valuation (S := S) hg x
  let b := RingNet.locBase S m.primeCompl
  obtain ⟨i,z,hz⟩ := b.exists_pt y
  refine ⟨i.val,fun he => i.mem (hm he),z,fun u hu => ?_⟩
  refine Eq.trans (Eq.symm ?_) (hz ▸ hy : X.map _ hg (X.map _ (b.ι_of i) z) = x)
  refine X.map_map_eq (ext ?_) _
  rw [RingHom.comp_assoc,hu]
  change (algebraMap S F).comp (RingHom.comp _ (b.of i)) = _
  rwa [b.ι_of]

private lemma through_basic {t : A} (ht : t ≠ 0) :
    ∃ g : Localization.Away t →+* F, g.comp (loc t) = algebraMap A F ∧
      Function.Injective g := by
  obtain ⟨g,hg⟩ := BasicLoc.lift t (algebraMap A F)
    (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A F)).mpr ht))
  let : Algebra (Localization.Away t) F := g.toAlgebra
  have : IsScalarTower A (Localization.Away t) F := .of_algebraMap_eq' hg.symm
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers t)
    (Localization.Away t) F
  exact ⟨g,hg,IsFractionRing.injective _ _⟩

private lemma global_lift (h : ¬ IsField A) (x : X.pts F) :
    ∃ y : X.pt (.id A), X.map (algebraMap A F) (g := algebraMap A F) rfl y = x := by
  choose t ht y hy using local_lift X h x
  have hv (p) : t p ≠ 0 := fun he => ht p (he ▸ p.asIdeal.zero_mem)
  obtain ⟨z,hz⟩ := glue_loc (X := X) (f := .id A)
    (show BasicCover t from fun p => ⟨p,ht p⟩) y (by
      intro p q
      obtain ⟨g,hg,H⟩ := through_basic (F := F) (mul_ne_zero (hv p) (hv q))
      refine X.map_injective_sep H hg ?_
      rw [map_map,map_map]
      exact (hy p _ _).trans (hy q _ _).symm)
  let p : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  obtain ⟨g,hg,-⟩ := through_basic (F := F) (hv p)
  exact ⟨z,(X.map_map_eq hg z).symm.trans (hz p ▸ hy p g hg)⟩

/-- Extension from the fraction field. -/
public lemma lift_dedekind {k : Type} [CommRing k] (Y : Sch k) [IsProper Y.scheme.hom]
    (h : ¬ IsField A) {a : k →+* A} {b : k →+* F} (e : (algebraMap A F).comp a = b) :
    Function.Surjective (Y.map (algebraMap A F) e) := by
  subst b
  have : IsProper (Y.bc a).scheme.hom :=
    MorphismProperty.of_isPullback (Y.isPullback_bc a) inferInstance
  intro x
  exact global_lift (Y.bc a) h x

end

/-- Two points agreeing on invariants are in the same orbit. -/
public lemma deck_orbit (G : Type) [Group G] [Finite G]
    {A L : Type} [CommRing A] [MulSemiringAction G A] [Field L] [CharZero L]
    (x y : A →+* L) (h : ∀ a, (∀ g : G, g • a = a) → x a = y a) :
    ∃ g : G, ∀ a, x a = y (g • a) := by
  classical
  let := Fintype.ofFinite G
  let z (u : A →+* L) (g : G) : A →* L :=
    (u.comp (MulSemiringAction.toRingHom G A g)).toMonoidHom
  have : ∑ g : G, Finsupp.single (z x g) (1 : L) =
      ∑ g : G, Finsupp.single (z y g) (1 : L) := by
    apply linearIndependent_monoidHom A L
    ext a
    simp only [map_sum, Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
    change ∑ g : G, x (g • a) = ∑ g : G, y (g • a)
    rw [← map_sum, ← map_sum]
    refine h _ (fun g => ?_)
    rw [Finset.smul_sum]
    simp_rw [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft g) (· • a)
  have e := DFunLike.congr_fun this (z x 1)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj] at e
  obtain ⟨g,hg⟩ := Finset.card_pos.mp (lt_of_lt_of_eq (Finset.card_pos.mpr ⟨1,by simp⟩) e)
  exact ⟨g, fun a => (congrArg x (one_smul G a).symm).trans
    (DFunLike.congr_fun (Finset.mem_filter.mp hg).2.symm a)⟩

open Polynomial

/-- Covering of the affine line: a finite group acts on field L and subring A,
with invariants respectively rational functions and polynomials. -/
public lemma affine_line_cover (G : Type) [Group G] [Finite G]
    {A L : Type} [CommRing A] [IsDomain A] [Field L] [CharZero L]
    [Algebra ℚ A] [Algebra A L] [MulSemiringAction G A] [MulSemiringAction G L]
    (hinj : Function.Injective (algebraMap A L))
    (j : ℚ[X] →+* A) (hj : Function.Injective j)
    (hfix : ∀ p, ∀ g : G, g • algebraMap A L (j p) = algebraMap A L (j p))
    (hinv : ∀ a : A, (∀ g : G, g • a = a) → ∃ p, j p = a)
    (hrat : ∀ x : L, (∀ g : G, g • x = x) →
      ∃ p q, x = algebraMap A L (j p) / algebraMap A L (j q))
    (hint : ∀ x : L, _root_.IsIntegral A x → ∃ a, algebraMap A L a = x) :
    IsDedekindDomain A ∧ (¬ IsField A) ∧ IsFractionRing A L ∧ Algebra.FiniteType ℚ A := by
  let : Algebra ℚ[X] A := j.toAlgebra
  let : Algebra ℚ[X] L := ((algebraMap A L).comp j).toAlgebra
  have : IsScalarTower ℚ[X] A L := .of_algebraMap_eq' rfl
  have : Algebra.IsInvariant ℚ[X] A G := ⟨hinv⟩
  have := Algebra.IsInvariant.isIntegral ℚ[X] A G
  have : IsIntegralClosure A ℚ[X] L := by
    refine ⟨hinj,fun {x} => ⟨fun hx => hint x hx.tower_top, ?_⟩⟩
    rintro ⟨a,rfl⟩
    exact IsIntegral.map (IsScalarTower.toAlgHom ℚ[X] A L) (Algebra.IsIntegral.isIntegral a)
  let K := FixedPoints.subfield G L
  let : Algebra ℚ[X] K := ((algebraMap ℚ[X] L).codRestrict K hfix).toAlgebra
  have : IsScalarTower ℚ[X] K L := .of_algebraMap_eq' rfl
  have : FaithfulSMul ℚ[X] K := (faithfulSMul_iff_algebraMap_injective ..).mpr
    fun _ _ e => hj (hinj (congrArg Subtype.val e))
  have : IsFractionRing ℚ[X] K := IsFractionRing.of_field _ _ (fun x => by
    obtain ⟨p,q,e⟩ := hrat x x.property
    exact ⟨p,q,Subtype.ext e⟩)
  have := IsIntegralClosure.finite ℚ[X] K L A
  exact ⟨IsIntegralClosure.isDedekindDomain ℚ[X] K L A,
    fun h => Polynomial.not_isField _ (isField_of_isIntegral_of_isField
      (show Function.Injective (algebraMap ℚ[X] A) from hj) h),
    IsIntegralClosure.isFractionRing_of_finite_extension ℚ[X] K L A,
    .trans (S := ℚ[X]) inferInstance inferInstance⟩

end BSD.P6.Esis.Y

end OAI.NumberTheory.BirchSwinnertonDyer
