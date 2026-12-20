module

public import OAI.AlgebraicGeometry.Blowup
import OAI.AlgebraicGeometry.Blowup.Charts

/-!
# Lifting to the affine blowup

A dominant map from the spectrum of a local domain lifts to the Rees blowup
exactly when the extended ideal is principal. The lift is then unique.

We embed the standard charts of `Blowup.Charts` into the fraction field of
the local domain, where the ratios `b / a` determine the lift.
The theorem `affine_lifting_and_properness` combines this criterion with
integrality, dominance and properness of the affine model.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.Blowup
universe u
open CategoryTheory _root_.AlgebraicGeometry

namespace Affine
variable {A : Type u} [CommRing A]

/-! ### The chart rings A[I/a] -/

variable {I : Ideal A}

abbrev Denominator (I : Ideal A) := {a : I // a.val ≠ 0}

lemma exists_denominator (hi : I ≠ ⊥) : Nonempty (Denominator I) := by
  obtain ⟨a, ha, ha'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  exact ⟨⟨⟨a, ha⟩, ha'⟩⟩

open IsLocalRing in
lemma exists_image_generator (hi : I ≠ ⊥) {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    (g : A →+* R) (hg : Function.Injective g) (hp : (I.map g).IsPrincipal) :
    ∃ a : Denominator I, I.map g ≤ Ideal.span {g a.val} := by
  obtain ⟨⟨d, hd⟩⟩ := hp
  change I.map g = Ideal.span {d} at hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hi <| (Ideal.map_eq_bot_iff_of_injective hg).mp (by simpa using hd)
  -- Some image does not lie in d times the maximal ideal.
  have h : ¬ I ≤ Ideal.comap g (Ideal.span {d} * maximalIdeal R) := by
    intro h
    replace h := Ideal.map_le_iff_le_comap.mpr h
    rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton_mul] at h
    obtain ⟨z, hz, he⟩ := h
    have ez : z = 1 := mul_left_cancel₀ hd0 (he.trans (mul_one d).symm)
    simp [ez] at hz
  obtain ⟨a, ha, ha'⟩ := SetLike.not_le_iff_exists.mp h
  have ha0 : a ≠ 0 := fun e ↦ ha' (e ▸ Ideal.zero_mem _)
  refine ⟨⟨⟨a, ha⟩, ha0⟩, ?_⟩
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hd ▸ Ideal.mem_map_of_mem g ha)
  have hbu : IsUnit b := by
    by_contra hbu
    exact ha' <| Ideal.mem_span_singleton_mul.mpr ⟨b, hbu, hb.symm⟩
  rw [hd, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  change g a ∣ d
  simpa [hb] using (mul_dvd_mul_left d (hbu.dvd (a := (1 : R))))

variable (K : Type u) [Field K] [Algebra A K]

def ratio (a : Denominator I) (b : I) : K :=
  algebraMap A K b.val / algebraMap A K a.val

/-- A[I/a] inside K. We assume injectivity of A → K only where needed. -/
def chart (a : Denominator I) : Subalgebra A K :=
  Algebra.adjoin A (Set.range (ratio K a))

variable {K}

lemma map_denominator_ne_zero (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    algebraMap A K a.val ≠ 0 := by simpa using hinj.ne a.property

lemma ratio_mul (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (b : I) :
    ∃ x : chart K a, x.val = ratio K a b ∧
      x * algebraMap A _ a.val = algebraMap A _ b.val :=
  ⟨⟨ratio K a b, Algebra.subset_adjoin ⟨b, rfl⟩⟩, rfl,
    Subtype.ext <| div_mul_cancel₀ _ (map_denominator_ne_zero hinj a)⟩

-- Ratios force uniqueness.
lemma chart_ext (hinj : Function.Injective (algebraMap A K)) (a : Denominator I)
    (φ : chart K a →ₐ[A] K) :
    φ = (chart K a).val := by
  apply AlgHom.ext_of_eq_adjoin (S := chart K a) (s := Set.range (ratio K a)) rfl
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx, hx'⟩ := ratio_mul hinj a b
  have h (f : chart K a →ₐ[A] K) := congrArg f hx'
  simp only [map_mul, AlgHom.commutes] at h
  rw [← show x = ⟨ratio K a b, _⟩ from Subtype.ext hx]
  exact mul_right_cancel₀ (map_denominator_ne_zero hinj a)
    ((h φ).trans (h (chart K a).val).symm)

variable {R : Type u} [CommRing R] [Algebra A R]

lemma principal_of_lift (hinj : Function.Injective (algebraMap A K))
    (a : Denominator I) (φ : chart K a →ₐ[A] R) :
    (I.map (algebraMap A R)).IsPrincipal := by
  refine ⟨algebraMap A R a.val, le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr <| Ideal.mem_map_of_mem _ a.val.property)⟩
  intro b hb
  obtain ⟨x, -, hx⟩ := ratio_mul hinj a ⟨b, hb⟩
  exact Ideal.mem_span_singleton'.mpr ⟨φ x, by simpa using congrArg φ hx⟩

lemma exists_lift (hinj : Function.Injective (algebraMap A K))
    (ι : R →ₐ[A] K) (hι : Function.Injective ι) (a : Denominator I)
    (h : I.map (algebraMap A R) ≤ Ideal.span {algebraMap A R a.val}) :
    Nonempty (chart K a →ₐ[A] R) := by
  suffices hle : chart K a ≤ ι.range from
    ⟨(AlgEquiv.ofInjective _ hι).symm.toAlgHom.comp (Subalgebra.inclusion hle)⟩
  apply Algebra.adjoin_le
  rintro _ ⟨b, rfl⟩
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp (h <| Ideal.mem_map_of_mem _ b.property)
  exact ⟨x, (eq_div_iff (map_denominator_ne_zero hinj a)).mpr (by simpa using congrArg ι hx)⟩

/-! ### Maps into a scheme covered by these charts -/

def specAlg (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    Spec (.of R) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A R))

lemma dominant_spec_map {B : Type u} [CommRing B] (g : A →+* B)
    (hg : Function.Injective g) :
    IsDominant (Spec.map (CommRingCat.ofHom g)) :=
  ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical g).mpr (by
    rw [(RingHom.injective_iff_ker_eq_bot g).mp hg]
    exact bot_le)⟩

variable {Y : Scheme.{u}} {f : Y ⟶ Spec (.of A)}

section
variable {B : Type u} [CommRing B] [Algebra A B]
  (j : Spec (.of B) ⟶ Y) (hj : j ≫ f = specAlg A B)
include hj

lemma spec_over (φ : B →ₐ[A] R) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j) ≫ f = specAlg A R := by
  rw [Category.assoc, hj, specAlg, specAlg, ← Spec.map_comp]
  refine congrArg Spec.map (ConcreteCategory.hom_ext _ _ ?_)
  exact φ.commutes

lemma spec_factor [IsOpenImmersion j] [IsLocalRing R] (g : Spec (.of R) ⟶ Y)
    (hg : g ≫ f = specAlg A R)
    (h : g (IsLocalRing.closedPoint R) ∈ Set.range j) :
    ∃ φ : B →ₐ[A] R, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = g := by
  have hj' : Set.range g ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
      j.opensRange.isOpen h
  let φ := Spec.preimage (IsOpenImmersion.lift j g hj')
  have hφ : Spec.map φ ≫ j = g := (congrArg (· ≫ j) (Spec.map_preimage _)).trans
    (IsOpenImmersion.lift_fac j g hj')
  have : CommRingCat.ofHom (algebraMap A B) ≫ φ = CommRingCat.ofHom (algebraMap A R) := by
    apply Spec.map_injective
    rw [Spec.map_comp]
    change Spec.map φ ≫ specAlg A B = specAlg A R
    rw [← hj, ← Category.assoc, hφ, hg]
  exact ⟨{ φ.hom with commutes' := fun a ↦ ConcreteCategory.congr_hom this a }, hφ⟩

end

-- For every ambient field we have our open immersions, and these cover.
-- We don't need an explicit description of overlaps: irreducibility and
-- separatedness do the work when proving uniqueness.
def HasCharts (I : Ideal A) (f : Y ⟶ Spec (.of A)) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra A K], Function.Injective (algebraMap A K) →
    ∃ j : ∀ a : Denominator I, Spec (.of (chart K a)) ⟶ Y,
      (∀ a, j a ≫ f = specAlg A _) ∧
      (∀ a, IsOpenImmersion (j a)) ∧
      ∀ y : Y, ∃ a, y ∈ Set.range (j a)

section
variable (hc : HasCharts I f)
include hc

lemma field_unique [PreirreducibleSpace Y]
    (hinj : Function.Injective (algebraMap A K))
    (g g' : Spec (.of K) ⟶ Y) (hg : g ≫ f = specAlg A K) (hg' : g' ≫ f = specAlg A K) :
    g = g' := by
  obtain ⟨j, hj, hop, hcov⟩ := hc K hinj
  obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint K))
  -- In the a-chart the first point can only be induced by A[I/a] ↪ K,
  -- so its image is the generic point.
  have hgdom : IsDominant g := by
    obtain ⟨φ, rfl⟩ := spec_factor _ (hj a) g hg ha
    have : IsDominant (j a) := ⟨(j a).opensRange.isOpen.dense (Set.range_nonempty _)⟩
    have : IsDominant (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      dominant_spec_map _ (by rw [chart_ext hinj a φ]; exact Subtype.val_injective)
    infer_instance
  -- Thus the image meets any other chart.
  obtain ⟨b, hb'⟩ := hcov (g' (IsLocalRing.closedPoint K))
  obtain ⟨x, hb⟩ := g.denseRange.exists_mem_open (j b).opensRange.isOpen (Set.range_nonempty _)
  obtain rfl : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
  obtain ⟨φ, rfl⟩ := spec_factor _ (hj b) g hg hb
  obtain ⟨φ', rfl⟩ := spec_factor _ (hj b) g' hg' hb'
  rw [chart_ext hinj b φ, chart_ext hinj b φ']

variable [IsDomain R]

lemma unique [PreirreducibleSpace Y] [IsSeparated f]
    (hinj : Function.Injective (algebraMap A R)) (g g' : Spec (.of R) ⟶ Y)
    (hg : g ≫ f = specAlg A R) (hg' : g' ≫ f = specAlg A R) :
    g = g' := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have : IsDominant (specAlg R (FractionRing R)) := dominant_spec_map _ hR
  -- By separatedness, reduce to field-valued points.
  apply ext_of_isDominant_of_isSeparated f (hg.trans hg'.symm) (specAlg R (FractionRing R))
  have hcomp : specAlg R (FractionRing R) ≫ specAlg A R = specAlg A (FractionRing R) := by
    unfold specAlg
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact field_unique hc
    (by rw [IsScalarTower.algebraMap_eq A R _]; exact hR.comp hinj) _ _
    (by rw [Category.assoc, hg, hcomp]) (by rw [Category.assoc, hg', hcomp])

lemma exists_iff [IsLocalRing R] (hi : I ≠ ⊥) (hinj : Function.Injective (algebraMap A R)) :
    (∃ g : Spec (.of R) ⟶ Y, g ≫ f = specAlg A R) ↔
      (I.map (algebraMap A R)).IsPrincipal := by
  have hR := IsFractionRing.injective R (FractionRing R)
  have hK : Function.Injective (algebraMap A (FractionRing R)) := by
    rw [IsScalarTower.algebraMap_eq A R _]
    exact hR.comp hinj
  -- Use charts inside Frac R throughout.
  obtain ⟨j, hj, hop, hcov⟩ := hc (FractionRing R) hK
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha⟩ := hcov (g (IsLocalRing.closedPoint R))
    obtain ⟨φ, -⟩ := spec_factor _ (hj a) g hg ha
    exact principal_of_lift hK a φ
  · rintro hp
    obtain ⟨a, ha⟩ := exists_image_generator hi _ hinj hp
    obtain ⟨φ⟩ := exists_lift hK (IsScalarTower.toAlgHom A R _) hR a ha
    exact ⟨_, spec_over _ (hj a) φ⟩

lemma dominant [IsDomain A] (hi : I ≠ ⊥) : IsDominant f := by
  obtain ⟨g, hg⟩ := (exists_iff hc hi (IsFractionRing.injective A (FractionRing A))).mpr
    (by infer_instance)
  have : IsDominant (g ≫ f) := hg ▸ dominant_spec_map _ (IsFractionRing.injective _ _)
  exact IsDominant.of_comp g f

lemma reduced [IsDomain A] : _root_.AlgebraicGeometry.IsReduced Y := by
  obtain ⟨j, -, hop, hcov⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  have (y : Y) : _root_.IsReduced (Y.presheaf.stalk y) := by
    obtain ⟨a, x, rfl⟩ := hcov y
    exact isReduced_of_injective _
      (asIso <| (j a).stalkMap x).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

lemma nonempty [IsDomain A] (hi : I ≠ ⊥) : Nonempty Y := by
  obtain ⟨j, -⟩ := hc (FractionRing A) (IsFractionRing.injective _ _)
  obtain ⟨a⟩ := exists_denominator hi
  exact Nonempty.map (j a) inferInstance

end

/-! ### The standard Rees charts inside a field -/

-- Embedding A[1/a] in K carries the coefficient fractions to the ratios b/a.
lemma exists_chart_immersion (hinj : Function.Injective (algebraMap A K)) (a : Denominator I) :
    ∃ j : Spec (.of (chart K a)) ⟶ affineBlowup I,
      j ≫ affineBlowupToSpec I = specAlg A _ ∧ IsOpenImmersion j ∧
      ∀ y : affineBlowup I, y ∈ Proj.basicOpen (reesGrade I) (reesGenerator I a.val) →
        y ∈ Set.range j := by
  have ha := map_denominator_ne_zero hinj a
  have hu (d : Submonoid.powers a.val.val) : IsUnit (algebraMap A K d.val) := by
    obtain ⟨_, n, rfl⟩ := d
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr ha).pow n
  let f : Localization.Away a.val.val →ₐ[A] K :=
    IsLocalization.liftAlgHom (f := Algebra.ofId A K) hu
  have hf : Function.Injective f := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro x y
    constructor
    · intro h
      exact (f.commutes x).symm.trans ((congrArg f h).trans (f.commutes y))
    · intro h
      rw [hinj h]
  have hr (b : I) : f (baseFraction a.val.val 1 b.val) = ratio K a b := by
    change (IsLocalization.lift hu) (baseFraction a.val.val 1 b.val) = _
    rw [baseFraction, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
    change algebraMap A K b.val = algebraMap A K (a.val.val ^ 1) * ratio K a b
    rw [pow_one, ratio, mul_comm, div_mul_cancel₀ _ ha]
  have him : (blowupChartImage I a.val).map f = chart K a := by
    rw [blowupChartImage_eq_adjoin, ← Algebra.adjoin_image, ← Set.range_comp, chart]
    exact congrArg (fun g : I → K ↦ Algebra.adjoin A (Set.range g)) (funext hr)
  let F : blowupChart I a.val →+* chart K a :=
    (f.toRingHom.comp (blowupChartToLocalization I a.val)).codRestrict
      (chart K a).toSubring (fun x ↦ by rw [← him]; exact ⟨_, ⟨x, rfl⟩, rfl⟩)
  have hb : Function.Bijective F := by
    constructor
    · intro x y h
      exact blowupChartToLocalization_injective I a.val (hf (congrArg Subtype.val h))
    · rintro ⟨z, hz⟩
      rw [← him] at hz
      obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := hz
      exact ⟨x, rfl⟩
  have hc (r : A) : F (blowupChartConstants I a.val r) = algebraMap A _ r := by
    apply Subtype.ext
    change f (blowupChartToLocalization I a.val (blowupChartConstants I a.val r)) = algebraMap A K r
    rw [blowupChartToLocalization_constants, f.commutes]
  have : IsIso (CommRingCat.ofHom F) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  refine ⟨Spec.map (CommRingCat.ofHom F) ≫
    Proj.awayι (reesGrade I) _ (reesGenerator_mem I a.val) one_pos, ?_, inferInstance, ?_⟩
  · unfold specAlg
    rw [Category.assoc, affineBlowup_chart_structureMap, ← Spec.map_comp]
    exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ hc)
  · intro y hy
    rw [← Proj.opensRange_awayι _ _ (reesGenerator_mem I a.val) one_pos] at hy
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x, rfl⟩ := (Spec.map (CommRingCat.ofHom F)).homeomorph.surjective x
    exact ⟨x, rfl⟩

lemma hasCharts (I : Ideal A) : HasCharts I (affineBlowupToSpec I) := by
  intro K _ _ hinj
  choose j hj hop hcov using exists_chart_immersion (I := I) hinj
  refine ⟨j, hj, hop, fun y ↦ ?_⟩
  obtain ⟨a, ha, hy⟩ := exists_nonzero_chart I y
  exact ⟨⟨a, ha⟩, hcov ⟨a, ha⟩ y hy⟩

/-! ### Integrality and properness -/

variable {B : Type u} [CommRing B] [Algebra A B]
  (ℬ : ℕ → Submodule A B) [GradedRing ℬ]

lemma irreducible_proj [IsDomain B] (h : Nonempty (Proj ℬ)) :
    IrreducibleSpace (Proj ℬ) := by
  change IrreducibleSpace (ProjectiveSpectrum ℬ)
  obtain ⟨p⟩ : Nonempty (ProjectiveSpectrum ℬ) := h
  let η : ProjectiveSpectrum ℬ :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; infer_instance,
      fun h ↦ p.not_irrelevant_le (h.trans bot_le)⟩
  have hη : closure {η} = ⊤ := eq_top_iff.mpr fun q _ ↦
    (ProjectiveSpectrum.le_iff_mem_closure _ _ _).mp
      ((ProjectiveSpectrum.as_ideal_le_as_ideal _ _ _).mp bot_le)
  rw [irreducibleSpace_def, ← hη]
  exact isIrreducible_singleton.closure

end Affine

/-- The blowup over an affine base, with its lifting property. -/
public theorem affine_lifting_and_properness {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] (I : Ideal A) (hi : I ≠ ⊥) :
    AffineLiftCriterion I (affineBlowupToSpec I) ∧ IsIntegral (affineBlowup I) ∧
      IsDominant (affineBlowupToSpec I) ∧ IsProper (affineBlowupToSpec I) := by
  have hc := Affine.hasCharts I
  have hir : IrreducibleSpace (affineBlowup I) :=
    Affine.irreducible_proj _ (Affine.nonempty hc hi)
  refine ⟨?_, (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨hir, Affine.reduced hc⟩, Affine.dominant hc hi, inferInstance⟩
  intro R _ _ _ g hg
  let := g.toAlgebra
  exact ⟨Affine.exists_iff hc hi hg, fun {_ _} ↦ Affine.unique hc hg _ _⟩

end OAI.AlgebraicGeometry.Blowup
