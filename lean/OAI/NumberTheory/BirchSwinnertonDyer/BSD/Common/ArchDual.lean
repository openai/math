module
public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Dual numbers and scheme points

Auxiliary facts for Lie algebras.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace BSD.Common.Arch

/-- A family of ring maps jointly injective and jointly covering Spec
jointly detects points of any scheme. -/
theorem eq_of_joint {R : CommRingCat} {ι : Type*} (S : ι → CommRingCat)
    (φ : ∀ i, R ⟶ S i) (hinj : ∀ a b, (∀ i, φ i a = φ i b) → a = b)
    (hcov : ∀ x : Spec R, ∃ i y, Spec.map (φ i) y = x) {X : Scheme}
    (f g : Spec R ⟶ X)
    (h : ∀ i, Spec.map (φ i) ≫ f = Spec.map (φ i) ≫ g) :
    f = g := by
  have surj : Function.Surjective (equalizer.ι f g) := by
    intro x
    obtain ⟨i, y, rfl⟩ := hcov x
    exact ⟨equalizer.lift _ (h i) y, by rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]⟩
  let : IsClosedImmersion (equalizer.ι f g) :=
    .of_isPreimmersion _ (by rw [surj.range_eq]; exact isClosed_univ)
  have : IsIso (equalizer.ι f g) := by
    apply IsClosedImmersion.isIso_of_injective_of_isAffine
    intro a b hab
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1
    refine hinj _ _ (fun i ↦ ?_)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Scheme.ΓSpecIso_naturality, ← equalizer.lift_ι _ (h i), Scheme.Hom.comp_appTop]
    simp only [ConcreteCategory.comp_apply, hab]
  rw [← cancel_epi (equalizer.ι f g), equalizer.condition]

variable {R S : Type} [CommRing R] [CommRing S]

lemma spec_trivSq_surjective {M : Type} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] :
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom R R M).toRingHom)) := by
  let φ := (TrivSqZeroExt.fstHom R R M).toRingHom
  have h : Function.Surjective φ := fun r ↦ ⟨⟨r, 0⟩, rfl⟩
  change Function.Surjective (PrimeSpectrum.comap φ)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ h,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  rintro ⟨r, m⟩ hr
  change r = 0 at hr
  subst r
  apply mem_nilradical.mpr
  exact ⟨2, by rw [pow_two]; ext <;> simp⟩

lemma pair_ext {X : Scheme}
    (f g : Spec (.of (TrivSqZeroExt R (R × R))) ⟶ X)
    (h₁ : let p := Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (LinearMap.fst R R R)).toRingHom)
      p ≫ f = p ≫ g)
    (h₂ : let p := Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.map (LinearMap.snd R R R)).toRingHom)
      p ≫ f = p ≫ g) :
    f = g := by
  let q (i : Bool) := if i then LinearMap.fst R R R else LinearMap.snd R R R
  refine eq_of_joint (fun _ : Bool ↦ CommRingCat.of (DualNumber R))
    (fun i ↦ CommRingCat.ofHom (TrivSqZeroExt.map (q i)).toRingHom) ?_ ?_ _ _ ?_
  · intro a b h
    change ∀ i, TrivSqZeroExt.map (q i) a = TrivSqZeroExt.map (q i) b at h
    refine TrivSqZeroExt.ext ?_ (Prod.ext ?_ ?_)
    · simpa only [TrivSqZeroExt.fst_map] using congrArg TrivSqZeroExt.fst (h true)
    · simpa only [TrivSqZeroExt.snd_map] using! congrArg TrivSqZeroExt.snd (h true)
    · simpa only [TrivSqZeroExt.snd_map] using! congrArg TrivSqZeroExt.snd (h false)
  · intro x
    obtain ⟨y, rfl⟩ := spec_trivSq_surjective x
    refine ⟨true, Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom R R R).toRingHom) y, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Spec.map_comp]
    apply congrArg (fun φ ↦ Spec.map φ y)
    ext a
    exact TrivSqZeroExt.fst_map (q true) a
  · rintro (_ | _)
    · exact h₂
    · exact h₁

end BSD.Common.Arch

namespace BSD.Common.DualNum

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Reduction modulo the dual-number infinitesimal. -/
abbrev proj (R : Type*) [CommRing R] : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

@[simp]
lemma proj_apply (x : DualNumber R) : proj R x = x.fst := rfl

/-- Functoriality of dual numbers. -/
def map (φ : R →+* S) : DualNumber R →+* DualNumber S where
  toFun x := ⟨φ x.fst, φ x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp]
lemma map_fst (φ : R →+* S) (x : DualNumber R) : (map φ x).fst = φ x.fst := rfl

@[simp]
lemma map_snd (φ : R →+* S) (x : DualNumber R) : (map φ x).snd = φ x.snd := rfl

@[simp]
lemma map_id (R : Type*) [CommRing R] : map (.id R) = .id _ := rfl

lemma map_comp (ψ : S →+* T) (φ : R →+* S) : map (ψ.comp φ) = (map ψ).comp (map φ) := rfl

lemma proj_comp_map (φ : R →+* S) : (proj S).comp (map φ) = φ.comp (proj R) := rfl

@[simp]
lemma algebraMap_fst (x : R) : ((algebraMap R (DualNumber R)) x).fst = x := rfl

@[simp]
lemma algebraMap_snd (x : R) : ((algebraMap R (DualNumber R)) x).snd = 0 := rfl

lemma map_comp_algebraMap (φ : R →+* S) :
    (map φ).comp (algebraMap R _) = (algebraMap S (DualNumber S)).comp φ := by
  ext x <;> simp

/-- Rescale the dual-number infinitesimal. -/
def scale (a : R) : DualNumber R →+* DualNumber R where
  toFun x := ⟨x.fst, a * x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by
    ext
    · rfl
    · simp
      ring

@[simp]
lemma scale_fst (a : R) (x : DualNumber R) : (scale a x).fst = x.fst := rfl

@[simp]
lemma scale_snd (a : R) (x : DualNumber R) : (scale a x).snd = a * x.snd := rfl

lemma scale_comp_algebraMap (a : R) :
    (scale a).comp (algebraMap R _) = algebraMap R (DualNumber R) := by
  ext <;> simp

lemma scale_zero : scale (0 : R) = (algebraMap R _).comp (proj R) := by
  ext <;> simp

lemma scale_one : scale (1 : R) = .id _ := by ext <;> simp

lemma scale_mul (a b : R) : scale (a * b) = (scale a).comp (scale b) := by
  ext <;> simp

lemma map_comp_scale (φ : R →+* S) (a : R) :
    (map φ).comp (scale a) = (scale (φ a)).comp (map φ) := by
  ext <;> simp

end BSD.Common.DualNum

end OAI.NumberTheory.BirchSwinnertonDyer
