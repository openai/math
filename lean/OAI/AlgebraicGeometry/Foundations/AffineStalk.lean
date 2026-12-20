module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# Sections and stalks over an affine base

For `f : X ⟶ Spec R`, `baseStalk f x` maps `R` to the local ring at `x`.
It agrees with the map via sections on any neighborhood and is natural
in `X` and in the base. Local finite type of `f` gives essential finite
type on stalks.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Hom

namespace OAI.AlgebraicGeometry.Foundations

section BaseMap

variable {X Y : Scheme.{u}} {R S : CommRingCat.{u}}

/-- The map from the affine base to the stalk. -/
def baseStalk (f : X ⟶ Spec R) (x : X) : R →+* X.presheaf.stalk x :=
  (Spec.preimage (X.fromSpecStalk x ≫ f)).hom

lemma specMap_baseStalk (f : X ⟶ Spec R) (x : X) :
    Spec.map (CommRingCat.ofHom (baseStalk f x)) = X.fromSpecStalk x ≫ f :=
  Spec.map_preimage _

lemma baseStalk_comp_SpecMap (f : X ⟶ Spec R) (φ : S ⟶ R) (x : X) :
    baseStalk (f ≫ Spec.map φ) x = (baseStalk f x).comp φ.hom := by
  unfold baseStalk
  rw [← Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  rfl

lemma baseStalk_comp (f : X ⟶ Y) (g : Y ⟶ Spec R) (x : X) :
    baseStalk (f ≫ g) x = (f.stalkMap x).hom.comp (baseStalk g (f x)) := by
  unfold baseStalk
  rw [← Category.assoc, ← SpecMap_stalkMap_fromSpecStalk, Category.assoc,
    Spec.preimage_comp, Spec.preimage_map]
  rfl

lemma baseStalk_id (x : Spec R) :
    baseStalk (𝟙 (Spec R)) x =
      ((ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial).hom := by
  unfold baseStalk
  rw [Category.comp_id, Spec.fromSpecStalk_eq, Spec.preimage_map]

lemma baseStalk_eq (f : X ⟶ Spec R) (x : X) :
    baseStalk f x = ((ΓSpecIso R).inv ≫ f.appTop ≫
      X.presheaf.germ ⊤ x trivial).hom := by
  calc
    _ = (f.stalkMap x).hom.comp (baseStalk (𝟙 (Spec R)) (f x)) := by
      rw [← baseStalk_comp, Category.comp_id]
    _ = _ := by
      erw [baseStalk_id, ← CommRingCat.hom_comp, Category.assoc,
        germ_stalkMap]
      rfl

lemma baseStalk_naturality {g : X ⟶ Y} {f : X ⟶ Spec R} {f' : Y ⟶ Spec S} {φ : S ⟶ R}
    (h : g ≫ f' = f ≫ Spec.map φ) (x : X) :
    (g.stalkMap x).hom.comp (baseStalk f' (g x)) = (baseStalk f x).comp φ.hom := by
  rw [← baseStalk_comp, h, baseStalk_comp_SpecMap]

lemma stalkSpecializes_comp_baseStalk (f : X ⟶ Spec R) {x y : X} (h : x ⤳ y) :
    (X.presheaf.stalkSpecializes h).hom.comp (baseStalk f y) = baseStalk f x := by
  unfold baseStalk
  rw [← SpecMap_stalkSpecializes_fromSpecStalk h, Category.assoc, Spec.preimage_comp,
    Spec.preimage_map]
  rfl

end BaseMap

section Sections

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

/-- The map to sections for a scheme over an affine base. -/
def baseApp (f : X ⟶ Spec R) (U : X.Opens) : R →+* Γ(X, U) :=
  ((ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top).hom

lemma germ_comp_baseApp (f : X ⟶ Spec R) {U : X.Opens} {x : X} (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (baseApp f U) = baseStalk f x := by
  erw [baseStalk_eq, baseApp, ← CommRingCat.hom_comp, Category.assoc, appLE,
    Category.assoc, TopCat.Presheaf.germ_res]
  rfl

lemma finiteType_baseApp (f : X ⟶ Spec R) [LocallyOfFiniteType f] {U : X.Opens}
    (hU : IsAffineOpen U) : (baseApp f U).FiniteType := by
  rw [baseApp, CommRingCat.hom_comp, RingHom.finiteType_respectsIso.cancel_left_isIso]
  exact LocallyOfFiniteType.finiteType_appLE f (isAffineOpen_top _) hU _

lemma essFiniteType_baseStalk (f : X ⟶ Spec R) [LocallyOfFiniteType f] (x : X) :
    (baseStalk f x).EssFiniteType := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [← germ_comp_baseApp f hx]
  apply (finiteType_baseApp f hU).essFiniteType.comp
  let := (X.presheaf.germ U x hx).hom.toAlgebra
  let M := (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
  have : IsLocalization M (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  exact Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk x) M

end Sections

section Localization

variable {X : Scheme.{u}} {R : CommRingCat.{u}}

/-- For open immersion into an affine scheme, the natural base-to-stalk map is
localization at the corresponding prime. -/
lemma isLocalization_baseStalk (f : X ⟶ Spec R) [IsOpenImmersion f] (x : X) :
    letI := (baseStalk f x).toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk x) (show PrimeSpectrum R from f x).asIdeal := by
  have e := baseStalk_comp f (𝟙 _) x
  rw [Category.comp_id, baseStalk_id] at e
  rw [e]
  let p : PrimeSpectrum R := f x
  let t : (structurePresheafInCommRingCat R).stalk p ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    p.asIdeal.primeCompl t).mp inferInstance

end Localization

end OAI.AlgebraicGeometry.Foundations
