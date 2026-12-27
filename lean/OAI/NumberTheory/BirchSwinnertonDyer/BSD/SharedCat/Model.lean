module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Serre.Defs

/-!
# Strict lift through a localization bijective on objects

Assuming bijective on objects, we specify a compatible map on objects
for the lifted functor.

We also give an opaque model of the Serre quotient on a given object type.
(In rank ultralimits, we want explicit objects but not explicit fractions
or paths to unfold definitionally.)
-/

@[expose] public section

noncomputable section

universe v v' v'' u u' u''

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable {E : Type u''} [Category.{v''} E]

/-- Morphism data for a functor with specified object map. -/
structure MapPart (obj : C → D) where
  map {X Y} : (X ⟶ Y) → (obj X ⟶ obj Y)
  map_id (X) : map (𝟙 X) = 𝟙 _
  map_comp {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) : map (f ≫ g) = map f ≫ map g

/-- The functor with this data. -/
def MapPart.functor {obj : C → D} (m : MapPart obj) : C ⥤ D :=
  { m with obj }

private def part (F : C ⥤ D) : MapPart F.obj :=
  ⟨F.map, F.map_id, F.map_comp⟩

namespace StrictLocalization

variable (Q : C ⥤ D) {W : MorphismProperty C} [Q.IsLocalization W]
variable (hQ : Function.Bijective Q.obj)

variable (F : C ⥤ E) (hF : W.IsInvertedBy F)
variable (obj : D → E) (e : ∀ X, obj (Q.obj X) = F.obj X)

include hF hQ e

lemma exists_lift : ∃ m : MapPart obj, Q ⋙ m.functor = F := by
  let G := Localization.lift F hF Q
  let α : Q ⋙ G ≅ F := Localization.fac F hF Q
  obtain ⟨i, hi⟩ := (Equiv.piCongrLeft' (fun Y => G.obj Y ≅ obj Y)
    (Equiv.ofBijective Q.obj hQ).symm).surjective
      (fun X => α.app X ≪≫ eqToIso (e X).symm)
  have hi' (X) : i (Q.obj X) = α.app X ≪≫ eqToIso (e X).symm := congrFun hi X
  refine ⟨part (G.copyObj obj i), CategoryTheory.Functor.ext e ?_⟩
  intro X Y f
  change (i (Q.obj X)).inv ≫ G.map (Q.map f) ≫ (i (Q.obj Y)).hom =
    eqToHom (e X) ≫ F.map f ≫ eqToHom (e Y).symm
  rw [hi', hi']
  change (eqToHom (e X) ≫ α.inv.app X) ≫ (Q ⋙ G).map f ≫ α.hom.app Y ≫
    eqToHom (e Y).symm = _
  rw [Category.assoc, α.hom.naturality_assoc, Iso.inv_hom_id_app_assoc]

/-- Strict lift of a functor, specifying a compatible object map. -/
def lift : D ⥤ E :=
  (exists_lift Q hQ F hF obj e).choose.functor

lemma lift_obj (Y) : (lift Q hQ F hF obj e).obj Y = obj Y := rfl

lemma fac : Q ⋙ lift Q hQ F hF obj e = F :=
  (exists_lift Q hQ F hF obj e).choose_spec

lemma lift_map {X Y : C} (f : X ⟶ Y) :
    (lift Q hQ F hF obj e).map (Q.map f) = eqToHom (e X) ≫ F.map f ≫ eqToHom (e Y).symm :=
  Functor.congr_hom (fac Q hQ F hF obj e) f

/-- Factorization isomorphism with `eqToHom` components. -/
def facIso : Q ⋙ lift Q hQ F hF obj e ≅ F :=
  NatIso.ofComponents (fun X => eqToIso (e X)) (by
    intro X Y f
    change (lift Q hQ F hF obj e).map (Q.map f) ≫ eqToHom (e Y) = eqToHom (e X) ≫ F.map f
    erw [lift_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])

omit hF hQ e

variable (W)
include W

/-- To check naturality on arrows between `Q.obj`s, suffice to check mapped arrows. -/
lemma naturality (G H : D ⥤ E) (α : ∀ X : C, G.obj (Q.obj X) ⟶ H.obj (Q.obj X))
    (h : ∀ {X Y : C} (f : X ⟶ Y), G.map (Q.map f) ≫ α Y = α X ≫ H.map (Q.map f))
    {X Y : C} (f : Q.obj X ⟶ Q.obj Y) :
    G.map f ≫ α Y = α X ≫ H.map f := by
  let a : Q ⋙ G ⟶ Q ⋙ H := ⟨α, fun _ _ f => h f⟩
  let ff := Localization.fullyFaithfulWhiskeringLeft Q W E
  let b : G ⟶ H := ff.preimage a
  have hb (X) : b.app (Q.obj X) = α X :=
    NatTrans.congr_app (ff.map_preimage a) X
  rw [← hb, ← hb]
  exact b.naturality _

lemma uniq (hQ : Function.Surjective Q.obj) (G H : D ⥤ E) (g : Q ⋙ G = Q ⋙ H) :
    G = H := by
  have e (X : D) : G.obj X = H.obj X := by
    obtain ⟨X, rfl⟩ := hQ X
    exact Functor.congr_obj g X
  refine CategoryTheory.Functor.ext e ?_
  intro X Y f
  obtain ⟨X, rfl⟩ := hQ X
  obtain ⟨Y, rfl⟩ := hQ Y
  have := naturality Q W G H (fun X => eqToHom (e _))
    (fun x => by
      simpa only [eqToHom_app] using! (eqToHom g).naturality x) f
  rw [← Category.assoc, ← this, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end StrictLocalization

namespace Serre

variable [Abelian C]

/-- An abelian Serre quotient on specified objects. -/
structure Model (P : ObjectProperty C) [P.IsSerreClass] {A : Type u'} (e : C ≃ A) where
  cat : Category.{max u v} A
  ab : Abelian A
  maps : MapPart e
  isLocalization : maps.functor.IsLocalization P.isoModSerre
  additive : maps.functor.Additive

variable (P : ObjectProperty C) [P.IsSerreClass]

local notation "W" => P.isoModSerre
local notation "Q" => P.isoModSerre.Q
local notation "Cq" => P.isoModSerre.Localization

private lemma nonempty_model_aux {A : Type u'} [cat : Category.{max u v} A]
    (e : C ≃ A) (s : A ≌ Cq) (i : ∀ X, (Q).obj X ≅ s.functor.obj (e X)) :
    Nonempty (Model P e) := by
  let t (X) : (Q ⋙ s.inverse).obj X ≅ e X :=
    s.inverse.mapIso (i X) ≪≫ s.unitIso.symm.app _
  let F := (Q ⋙ s.inverse).copyObj e t
  have h : F.IsLocalization W :=
    .of_equivalence_target Q W F s.symm ((Q ⋙ s.inverse).isoCopyObj e t)
  let := Localization.preadditive F W
  have ha := Localization.functor_additive F W
  exact ⟨⟨cat, ObjectProperty.SerreClassLocalization.abelian F P, part F, h, ha⟩⟩

lemma nonempty_model {A : Type u'} (e : C ≃ A) : Nonempty (Model P e) := by
  let f := e.symm.trans (Localization.Construction.objEquiv W)
  have : (inducedFunctor f).IsEquivalence := by
    have : (inducedFunctor f).EssSurj :=
      ⟨fun Y => ⟨f.symm Y, ⟨eqToIso (f.apply_symm_apply Y)⟩⟩⟩
    exact {}
  exact nonempty_model_aux P (A := InducedCategory Cq f) e (inducedFunctor f).asEquivalence
    fun X => (Q).mapIso (eqToIso (e.symm_apply_apply X).symm)

/-- An opaque model. Use its `.cat`, `.ab` as instances, and `.maps.functor`
for the localization. -/
opaque model {A : Type u'} (e : C ≃ A) : Model P e :=
  Classical.choice (nonempty_model P e)

end Serre

namespace StrictLocalization

section

variable [Preadditive C] [Preadditive D] [Preadditive E]

instance (Q : C ⥤ D) {W : MorphismProperty C} [Q.IsLocalization W]
    [W.HasLeftCalculusOfFractions] [Q.Additive] (hQ : Function.Bijective Q.obj)
    (F : C ⥤ E) [F.Additive] (hF : W.IsInvertedBy F)
    (obj : D → E) (e : ∀ X, obj (Q.obj X) = F.obj X) :
    (lift Q hQ F hF obj e).Additive := by
  rw [Localization.functor_additive_iff Q W, fac]
  infer_instance

instance {W : MorphismProperty C} [W.HasLeftCalculusOfFractions]
    (F : C ⥤ E) [F.Additive] (hF : W.IsInvertedBy F) :
    (Localization.Construction.lift F hF).Additive := by
  rw [Localization.functor_additive_iff W.Q W, Localization.Construction.fac]
  infer_instance

end

variable [Abelian C] [Preadditive D] [Abelian E]
variable (Q : C ⥤ D) [Q.Additive] {P : ObjectProperty C} [P.IsSerreClass]
    [Q.IsLocalization P.isoModSerre] (hQ : Function.Bijective Q.obj)
    (F : C ⥤ E) (hF : P.isoModSerre.IsInvertedBy F)
    (obj : D → E) (e : ∀ X, obj (Q.obj X) = F.obj X)

open ObjectProperty.SerreClassLocalization

instance [PreservesFiniteLimits F] : PreservesFiniteLimits (lift Q hQ F hF obj e) := by
  rw [← preservesFiniteLimits_comp_iff Q P, fac]
  infer_instance

instance [PreservesFiniteColimits F] : PreservesFiniteColimits (lift Q hQ F hF obj e) := by
  rw [← preservesFiniteColimits_comp_iff Q P, fac]
  infer_instance

end StrictLocalization

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
