module

public import OAI.AlgebraicGeometry.Blowup.FractionAlgebra
public import OAI.AlgebraicGeometry.Blowup.ReesAlgebra
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import OAI.AlgebraicGeometry.Blowup.Charts

/-!
# Affine atlas of the Rees blowup

The standard charts embed in `R[1/a]`. We use this embedding to prove
the fraction presentation of each chart, then identify the intersection
with the chart at `b` by inverting the ratio `b / a`.

`AffineAtlas.lift` glues unique lifts over the opens of a test scheme on
which the image of some `a ∈ I` generates the pulled-back ideal and is a
nonzerodivisor.
-/

namespace OAI.AlgebraicGeometry.Blowup

open _root_.AlgebraicGeometry CategoryTheory HomogeneousLocalization

noncomputable section
section Rees

variable {R : Type*} [CommRing R] {I : Ideal R}

/-! ## The fraction presentation of the Rees charts -/

variable (a : I)

local instance (priority := high) : CommRing (blowupChart I a) :=
  inferInstanceAs (CommRing (Away (reesGrade I) (reesGenerator I a)))

local instance : Algebra R (blowupChart I a) := (blowupChartConstants I a).toAlgebra

private lemma map_constant (r : R) :
    blowupChartToLocalization I a (algebraMap R (blowupChart I a) r) =
      algebraMap R (Localization.Away a.val) r :=
  blowupChartToLocalization_constants I a r

private lemma mul_baseFraction (n : ℕ) (b : R) :
    algebraMap R (Localization.Away a.val) a.val ^ n * baseFraction a.val n b =
      algebraMap R (Localization.Away a.val) b := by
  rw [← map_pow, baseFraction, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' (Localization.Away a.val) b
    (⟨a.val ^ n, n, rfl⟩ : Submonoid.powers a.val)

private lemma mul_ratio (b : I) :
    algebraMap R (blowupChart I a) a.val *
      Away.mk (reesGrade I) (reesGenerator_mem I a) 1 (reesGenerator I b) (reesGenerator_mem I b) =
      algebraMap R (blowupChart I a) b.val := by
  apply blowupChartToLocalization_injective I a
  rw [map_mul, map_constant, map_constant, blowupChartToLocalization_mk]
  simpa [baseFraction, reesGenerator] using mul_baseFraction a 1 b.val

private lemma is_rees_chart : IsBlowupChart I a.val (blowupChart I a) where
  mem := a.property
  map_eq_span := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ a.property))
    exact fun b hb => Ideal.mem_span_singleton.mpr ⟨_, (mul_ratio a ⟨b, hb⟩).symm⟩
  regular := by
    apply (Commute.isRegular_iff (mul_comm _)).mpr
    intro x y h
    apply blowupChartToLocalization_injective I a
    have hu : IsUnit (algebraMap R (Localization.Away a.val) a.val) :=
      IsLocalization.Away.algebraMap_isUnit _
    apply hu.isRegular.left
    simpa only [map_mul, map_constant] using congrArg (blowupChartToLocalization I a) h
  exists_fraction x := by
    obtain ⟨n, b, hb, he⟩ := (mem_range_blowupChartToLocalization_iff I a _).mp
      (Set.mem_range_self x)
    refine ⟨n, b, hb, blowupChartToLocalization_injective I a ?_⟩
    rw [map_mul, map_pow, map_constant, map_constant, ← he, mul_baseFraction]
  annihilated_by_pow r hr := by
    have h := congrArg (blowupChartToLocalization I a) hr
    rw [map_constant, map_zero, ← map_zero (algebraMap R _)] at h
    simpa only [mul_zero] using IsLocalization.Away.exists_of_eq a.val h

/-! ## The affine cover and its overlaps -/

/-- Affine charts indexed by the ideal, with intersections given by inverting a ratio. -/
public structure AffineAtlas (I : Ideal R) {Y : Scheme} (f : Y ⟶ Spec (.of R)) where
  map (a : I) : Spec (.of (BlowupChart I a)) ⟶ Y
  over (a : I) : map a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R _))
  isOpenImmersion (a : I) : IsOpenImmersion (map a)
  cover (y : Y) : ∃ a, y ∈ Set.range (map a)
  overlap (a b : I) :
    map a ⁻¹ᵁ (map b).opensRange = PrimeSpectrum.basicOpen ((isBlowupChart a.property).ratio b)

attribute [instance] AffineAtlas.isOpenImmersion

private def chartEquiv : blowupChart I a ≃ₐ[R] BlowupChart I a :=
  (is_rees_chart a).algEquiv (isBlowupChart a.property)

private lemma chartEquiv_ratio (b : I) :
    chartEquiv a (Away.isLocalizationElem (reesGenerator_mem I a) (reesGenerator_mem I b)) =
      (isBlowupChart a.property).ratio b := by
  refine ((isBlowupChart a.property).ratio_eq_iff b _).mpr ?_ |>.symm
  rw [← (chartEquiv a).commutes, ← (chartEquiv a).commutes (a : R), ← map_mul]
  congr 1
  simpa only [Away.isLocalizationElem, pow_one] using (mul_ratio a b).symm

private def compare : Spec (.of (BlowupChart I a)) ⟶ Spec (.of (blowupChart I a)) :=
  Spec.map (CommRingCat.ofHom (chartEquiv a).toRingEquiv.toRingHom)

local instance : IsIso (compare a) := by
  have : IsIso (CommRingCat.ofHom (chartEquiv a).toRingEquiv.toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (chartEquiv a).bijective
  unfold compare
  infer_instance

private def chartMap : Spec (.of (BlowupChart I a)) ⟶ affineBlowup I :=
  compare a ≫ Proj.awayι _ _ (reesGenerator_mem I a) one_pos

local instance : IsOpenImmersion (chartMap a) := by unfold chartMap; infer_instance

private lemma chartMap_over :
    chartMap a ≫ affineBlowupToSpec I = Spec.map (CommRingCat.ofHom (algebraMap R _)) := by
  rw [chartMap, Category.assoc, affineBlowup_chart_structureMap, compare, ← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ (chartEquiv a).commutes)

private lemma chartMap_opensRange :
    (chartMap a).opensRange = Proj.basicOpen (reesGrade I) (reesGenerator I a) := by
  unfold chartMap
  exact (Scheme.Hom.opensRange_comp_of_isIso _ _).trans (Proj.opensRange_awayι _ _ _ _)

private lemma chartMap_overlap (b : I) :
    chartMap a ⁻¹ᵁ (chartMap b).opensRange =
      PrimeSpectrum.basicOpen ((isBlowupChart a.property).ratio b) := by
  rw [chartMap_opensRange, chartMap, Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen _ _ _ (reesGenerator_mem I b) one_pos,
    compare, SpecMap_preimage_basicOpen, ← chartEquiv_ratio]
  rfl

/-- Proj of the Rees algebra admits the standard affine atlas. -/
public def affineAtlas (I : Ideal R) : AffineAtlas I (affineBlowupToSpec I) where
  map := chartMap
  over := chartMap_over
  isOpenImmersion _ := inferInstance
  cover y := by
    obtain ⟨a, -, ha⟩ := exists_nonzero_chart I y
    exact ⟨a, show y ∈ (chartMap a).opensRange from (chartMap_opensRange a).symm ▸ ha⟩
  overlap := chartMap_overlap

end Rees

/-! ## Lifts through the ratio charts -/

namespace AffineAtlas

universe u

variable {R : CommRingCat.{u}} {I : Ideal R}
variable {Y : Scheme.{u}} {f : Y ⟶ Spec R} (T : AffineAtlas I f)
variable {A : CommRingCat.{u}}

section Local
variable (φ : R ⟶ A) (a : I)

lemma factor (g : Spec A ⟶ Y) (hg : g ≫ f = Spec.map φ)
    (hr : Set.range g ⊆ Set.range (T.map a)) :
    ∃ ψ : CommRingCat.of (BlowupChart I a) ⟶ A,
      g = Spec.map ψ ≫ T.map a ∧
      ∀ r : R, ψ.hom (algebraMap R _ r) = φ.hom r := by
  let ψ := Spec.preimage (IsOpenImmersion.lift (T.map a) g hr)
  have e : Spec.map ψ ≫ T.map a = g := by
    rw [Spec.map_preimage, IsOpenImmersion.lift_fac]
  rw [← e, Category.assoc, T.over, ← Spec.map_comp] at hg
  exact ⟨ψ, e.symm, fun r => ConcreteCategory.congr_hom (Spec.map_injective hg) r⟩

variable (hr : IsRegular (φ.hom a))
variable (hi : I.map φ.hom ≤ Ideal.span {φ.hom a})
include hr hi

lemma local_mem [IsLocalRing A] (g : Spec A ⟶ Y) (hg : g ≫ f = Spec.map φ) :
    g (IsLocalRing.closedPoint A) ∈ Set.range (T.map a) := by
  obtain ⟨b, hb⟩ := T.cover (g (IsLocalRing.closedPoint A))
  obtain ⟨ψ, rfl, hψ⟩ := T.factor φ b g hg (by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      (T.map b).opensRange.isOpen hb)
  have hu : IsUnit (ψ.hom ((isBlowupChart b.property).ratio a)) := by
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (hi <| Ideal.mem_map_of_mem _ b.property)
    have he := congrArg ψ.hom ((isBlowupChart b.property).mul_ratio a)
    rw [map_mul, hψ, hψ, hz, mul_assoc] at he
    exact isUnit_iff_exists_inv.mpr ⟨z, by
      rw [mul_comm]
      exact hr.left (he.trans (mul_one _).symm)⟩
  change IsLocalRing.closedPoint A ∈ Spec.map ψ ⁻¹ᵁ (T.map b ⁻¹ᵁ (T.map a).opensRange)
  rw [T.overlap, SpecMap_preimage_basicOpen]
  exact fun h => h hu

lemma pivot_comp {B : CommRingCat.{u}} (ψ : A ⟶ B) (hψ : ψ.hom.Flat) :
    IsRegular ((φ ≫ ψ).hom a) ∧ I.map (φ ≫ ψ).hom ≤ Ideal.span {(φ ≫ ψ).hom a} := by
  let := ψ.hom.toAlgebra
  have : Module.Flat A B := hψ
  constructor
  · apply (Commute.isRegular_iff (mul_comm _)).mpr
    exact IsSMulRegular.of_flat (show IsSMulRegular A (φ.hom a) from hr.left) (S := B)
  · have h := Ideal.map_mono (f := ψ.hom) hi
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton] at h
    exact h

public lemma mem_range (g : Spec A ⟶ Y) (hg : g ≫ f = Spec.map φ) :
    Set.range g ⊆ Set.range (T.map a) := by
  rintro _ ⟨(x : PrimeSpectrum A), rfl⟩
  let B := Localization.AtPrime x.asIdeal
  let ψ := CommRingCat.ofHom (algebraMap A B)
  have e : Spec.map ψ (IsLocalRing.closedPoint B) = x :=
    PrimeSpectrum.ext Localization.AtPrime.under_maximalIdeal
  have hψ : ψ.hom.Flat := RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat A B)
  obtain ⟨hreg, hle⟩ := pivot_comp φ a hr hi ψ hψ
  rw [← e]
  exact T.local_mem (φ ≫ ψ) a hreg hle (Spec.map ψ ≫ g)
    (by rw [Category.assoc, hg, Spec.map_comp])

include T in
lemma unique_local (g g' : Spec A ⟶ Y) (hg : g ≫ f = Spec.map φ)
    (hg' : g' ≫ f = Spec.map φ) : g = g' := by
  obtain ⟨ψ, rfl, hψ⟩ := T.factor φ a g hg (T.mem_range φ a hr hi g hg)
  obtain ⟨ψ', rfl, hψ'⟩ := T.factor φ a g' hg' (T.mem_range φ a hr hi g' hg')
  have e : ψ.hom = ψ'.hom := (isBlowupChart a.property).ringHom_ext
    (by rw [hψ]; exact hr)
    (fun r => (hψ r).trans (hψ' r).symm)
  have e' : ψ = ψ' := by ext; rw [e]
  rw [e']

include T in
lemma unique_flat {Z : Scheme.{u}} (p : Z ⟶ Spec A) [Flat p]
    (g g' : Z ⟶ Y) (hg : g ≫ f = p ≫ Spec.map φ)
    (hg' : g' ≫ f = p ≫ Spec.map φ) : g = g' := by
  apply Z.affineCover.hom_ext
  suffices ∀ {B : CommRingCat} (j : Spec B ⟶ Z), Flat j → j ≫ g = j ≫ g' from
    fun i => this (Z.affineCover.f i) (inferInstance : Flat (Z.affineCover.f i))
  intro B j hj
  let ψ := Spec.preimage (j ≫ p)
  have hψ : ψ.hom.Flat := by
    apply (HasRingHomProperty.Spec_iff (P := @Flat)).mp
    rw [Spec.map_preimage]
    infer_instance
  obtain ⟨hreg, hle⟩ := pivot_comp φ a hr hi ψ hψ
  apply T.unique_local (φ ≫ ψ) a hreg hle
  · rw [Category.assoc, hg, Spec.map_comp, Spec.map_preimage, Category.assoc]
  · rw [Category.assoc, hg', Spec.map_comp, Spec.map_preimage, Category.assoc]

include T in
lemma lift_one :
    ∃ g : Spec A ⟶ Y, g ≫ f = Spec.map φ := by
  let ψ := CommRingCat.ofHom ((isBlowupChart a.property).liftRingHom φ.hom hr hi)
  refine ⟨Spec.map ψ ≫ T.map a, ?_⟩
  rw [Category.assoc, T.over, ← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _
    ((isBlowupChart a.property).liftRingHom_algebraMap φ.hom hr hi))

end Local

variable {X : Scheme.{u}} (i : X ⟶ Spec R)
open Limits

include T in
lemma lift_pivot_cover
    (h : ∀ x : X, ∃ (A : CommRingCat) (j : Spec A ⟶ X) (φ : R ⟶ A) (a : I),
        IsOpenImmersion j ∧ x ∈ Set.range j ∧ j ≫ i = Spec.map φ ∧
        IsRegular (φ.hom a) ∧ I.map φ.hom ≤ Ideal.span {φ.hom a}) :
    ∃! g : X ⟶ Y, g ≫ f = i := by
  choose A j φ a hj hc he hr hi using h
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers X (fun x => Spec (A x)) j
    (fun x => ⟨x, hc x⟩) hj
  have (x : X) : ∃ g : Spec (A x) ⟶ Y, g ≫ f = Spec.map (φ x) :=
    T.lift_one _ _ (hr x) (hi x)
  choose g hg using this
  have on_overlap (x y : X) :
      pullback.fst (j x) (j y) ≫ g x = pullback.snd (j x) (j y) ≫ g y := by
    apply T.unique_flat _ _ (hr x) (hi x) (pullback.fst (j x) (j y))
    · rw [Category.assoc, hg]
    · rw [Category.assoc, hg, ← he, ← he, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms g on_overlap, ?_, ?_⟩
  · change 𝒰.glueMorphisms g _ ≫ f = i
    apply 𝒰.hom_ext
    intro x
    erw [𝒰.ι_glueMorphisms_assoc]
    exact (hg x).trans (he x).symm
  · intro g' hg'
    change g' ≫ f = i at hg'
    apply 𝒰.hom_ext
    intro x
    erw [𝒰.ι_glueMorphisms]
    change X at x
    change j x ≫ g' = g x
    exact T.unique_local _ _ (hr x) (hi x) _ _ (by rw [Category.assoc, hg']; exact he x) (hg x)

/-- Localize at a point to find a generator that cuts out the divisor near it. -/
public lemma exists_generator (φ : R →+* A) (d : A) (hd : IsRegular d)
    (hi : I.map φ = Ideal.span {d}) (p : Ideal A) (hp : p ≠ ⊤)
    (s : Set R) (hs : Ideal.span s = I) :
    ∃ a ∈ s, ∃ b ∉ p, φ a = d * b := by
  let L := Ideal.comap φ (Ideal.span {d} * p)
  have h : ¬ I ≤ L := by
    intro h
    have h' := Ideal.map_le_iff_le_comap.mpr h
    rw [hi, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at h'
    obtain ⟨b, hb, he⟩ := h'
    have e : b = 1 := hd.left (he.trans (mul_one _).symm)
    exact hp ((p.eq_top_iff_one).mpr (e ▸ hb))
  rw [← hs, Ideal.span_le] at h
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp h
  obtain ⟨b, hb⟩ : d ∣ φ a :=
    Ideal.mem_span_singleton.mp (hi ▸ Ideal.mem_map_of_mem φ (hs ▸ Ideal.subset_span ha))
  exact ⟨a, ha, b, fun hbp =>
    ha' <| Ideal.mem_span_singleton_mul.mpr ⟨b, hbp, hb.symm⟩, hb⟩

include T in
/-- The atlas lift criterion in terms of affine-local sections. -/
public lemma lift
    (h : ∀ x : X, ∃ (A : CommRingCat) (j : Spec A ⟶ X) (φ : R ⟶ A) (d : A),
        IsOpenImmersion j ∧ x ∈ Set.range j ∧ j ≫ i = Spec.map φ ∧
        IsRegular d ∧ I.map φ.hom = Ideal.span {d}) :
    ∃! g : X ⟶ Y, g ≫ f = i := by
  apply T.lift_pivot_cover
  intro x
  obtain ⟨A, j, φ, d, hj, ⟨(p : PrimeSpectrum A), rfl⟩, he, hd, hi⟩ := h x
  obtain ⟨a, ha, b, hb, he'⟩ :=
    exists_generator φ.hom d hd hi p.asIdeal p.isPrime.ne_top I (Ideal.span_eq I)
  let B := Localization.Away b
  let ψ := CommRingCat.ofHom (algebraMap A B)
  have hu : IsUnit (algebraMap A B b) := IsLocalization.Away.algebraMap_isUnit b
  have : IsOpenImmersion (Spec.map ψ) := IsOpenImmersion.of_isLocalization b
  refine ⟨.of B, Spec.map ψ ≫ j, φ ≫ ψ, ⟨a, ha⟩, inferInstance, ?_, ?_, ?_, ?_⟩
  · have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
      rw [PrimeSpectrum.localization_away_comap_range B b]
      exact hb
    obtain ⟨q, rfl⟩ := this
    exact ⟨q, rfl⟩
  · rw [Category.assoc, he, Spec.map_comp]
  · change IsRegular (algebraMap A B (φ.hom a))
    rw [he', map_mul]
    refine IsRegular.mul ?_ hu.isRegular
    apply (Commute.isRegular_iff (mul_comm _)).mpr
    exact IsSMulRegular.of_flat (show IsSMulRegular A d from hd.left) (S := B)
  · change I.map ((algebraMap A B).comp φ.hom) ≤ Ideal.span {algebraMap A B (φ.hom a)}
    rw [← Ideal.map_map, hi, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton,
        he', map_mul]
    simpa only [mul_one] using mul_dvd_mul_left (algebraMap A B d) (hu.dvd (a := 1))

end AffineAtlas

end

end OAI.AlgebraicGeometry.Blowup
