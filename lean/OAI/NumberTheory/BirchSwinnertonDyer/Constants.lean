module

public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Extensions


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v u

namespace BSD.SharedCat

variable {C : Type u} [Category.{v} C]
    {D : Type*} [Category* D]

theorem essImage_of_retract_obj [IsIdempotentComplete C] (F : C ⥤ D) [F.Full] [F.Faithful]
    {X : D} {A : C} (r : Retract X (F.obj A)) : F.essImage X := by
  obtain ⟨p, hp⟩ := F.map_surjective (r.r ≫ r.i)
  have h : p ≫ p = p := F.map_injective (by simp [hp])
  obtain ⟨B, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split A p h
  have m : F.map i ≫ F.map e = 𝟙 _ := by rw [← F.map_comp, hie, F.map_id]
  have n : F.map e ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, hei, hp]
  refine ⟨B, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map e, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← n, Category.assoc, m, Category.comp_id, m]
  · rw [Category.assoc, ← Category.assoc (F.map e), n]
    simp

theorem extension_closed_of_isIso [Abelian C] [Abelian D] {F G : C ⥤ D}
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (P : ObjectProperty C) (h : ∀ X, IsIso (τ.app X) ↔ P X) :
    P.IsClosedUnderExtensions where
  prop_X₂_of_shortExact {S} hs := by
    rw [← h, ← h, ← h]
    have := hs.mono_f
    have := hs.epi_g
    exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' (S.mapNatTrans τ)
      (hs.map F) (hs.map G)

end BSD.SharedCat

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

variable {C : Type u} [Category.{v} C]

/-- The comparison duplicating an ind level. -/
def dup : Ind.map (Ind.yoneda (C := C)) ⟶ Ind.yoneda :=
  liftNatTrans (yonedaCompMapIso Ind.yoneda).hom

theorem dup_yoneda (A : C) :
    dup.app (Ind.yoneda.obj A) = (mapConstIso Ind.yoneda A).hom := by
  rw [dup, liftNatTrans_app]
  rfl

@[reassoc]
theorem map_dup {A : C} {X : Ind C} (f : Ind.yoneda.obj A ⟶ X) :
    (Ind.map Ind.yoneda).map f ≫ dup.app X =
      (mapConstIso Ind.yoneda A).hom ≫ Ind.yoneda.map f := by
  rw [dup.naturality, dup_yoneda]

instance (A : C) : IsIso (dup.app (Ind.yoneda.obj A)) := by rw [dup_yoneda]; infer_instance

theorem factors_of_factors_dup {X Y : Ind C} (f : X ⟶ Y)
    (g : Ind.yoneda.obj X ⟶ (Ind.map Ind.yoneda).obj Y)
    (e : g ≫ dup.app Y = Ind.yoneda.map f) :
    ∃ (A : C) (i : X ⟶ Ind.yoneda.obj A) (r : Ind.yoneda.obj A ⟶ Y), i ≫ r = f := by
  obtain ⟨j, k, h⟩ := stage (isColimitOfPreserves (Ind.map Ind.yoneda)
    Y.presentationIsColimit) g
  change Ind.yoneda.obj X ⟶ (Ind.map Ind.yoneda).obj (Ind.yoneda.obj _) at k
  change k ≫ (Ind.map Ind.yoneda).map (Y.presentationι j) = g at h
  rw [← h, Category.assoc, map_dup, ← Category.assoc] at e
  exact ⟨_, Ind.yoneda.preimage (k ≫ (mapConstIso _ _).hom), Y.presentationι j,
    Ind.yoneda.map_injective (by simpa using e)⟩

theorem isIso_dup_iff [IsIdempotentComplete C] (X : Ind C) :
    IsIso (dup.app X) ↔ Ind.yoneda.essImage X := by
  constructor
  · intro h
    obtain ⟨A, i, r, e⟩ := factors_of_factors_dup (𝟙 X) (inv (dup.app X)) (by simp)
    exact BSD.SharedCat.essImage_of_retract_obj _ ⟨i, r, e⟩
  · rintro ⟨A, ⟨e⟩⟩
    exact (dup.isIso_app_iff_of_iso e).mp inferInstance

instance [Abelian C] :
    (Ind.yoneda (C := C)).essImage.IsClosedUnderExtensions :=
  BSD.SharedCat.extension_closed_of_isIso dup _ isIso_dup_iff

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro

variable {C : Type u} [Category.{v} C]

/-- The comparison duplicating a pro level. -/
def dup : Pro.const ⟶ Pro.map (Pro.const (C := C)) :=
  liftNatTrans (constCompMapIso Pro.const).inv

theorem dup_const (A : C) :
    dup.app (Pro.const.obj A) = (mapConstIso Pro.const A).inv := by
  rw [dup, liftNatTrans_app]
  rfl

@[reassoc]
theorem dup_map {A : C} {X : Pro C} (f : X ⟶ Pro.const.obj A) :
    dup.app X ≫ (Pro.map Pro.const).map f =
      Pro.const.map f ≫ (mapConstIso Pro.const A).inv := by
  rw [← dup.naturality, dup_const]

instance (A : C) : IsIso (dup.app (Pro.const.obj A)) := by rw [dup_const]; infer_instance

theorem factors_of_factors_dup {X Y : Pro C} (f : X ⟶ Y)
    (g : (Pro.map Pro.const).obj X ⟶ Pro.const.obj Y)
    (e : dup.app X ≫ g = Pro.const.map f) :
    ∃ (A : C) (i : X ⟶ Pro.const.obj A) (r : Pro.const.obj A ⟶ Y), i ≫ r = f := by
  obtain ⟨j, k, h⟩ := stage (isLimitOfPreserves (Pro.map Pro.const)
    (presentationIsLimit X)) g
  change (Pro.map Pro.const).obj (Pro.const.obj _) ⟶ Pro.const.obj Y at k
  change (Pro.map Pro.const).map (presentationπ X j) ≫ k = g at h
  rw [← h, dup_map_assoc] at e
  exact ⟨_, presentationπ X j, Pro.const.preimage ((mapConstIso _ _).inv ≫ k),
    Pro.const.map_injective (by simpa using e)⟩

theorem isIso_dup_iff [IsIdempotentComplete C] (X : Pro C) :
    IsIso (dup.app X) ↔ Pro.const.essImage X := by
  constructor
  · intro h
    obtain ⟨A, i, r, e⟩ := factors_of_factors_dup (𝟙 X) (inv (dup.app X)) (by simp)
    exact essImage_of_retract_obj _ ⟨i, r, e⟩
  · rintro ⟨A, ⟨e⟩⟩
    exact (dup.isIso_app_iff_of_iso e).mp inferInstance

instance [Abelian C] :
    (Pro.const (C := C)).essImage.IsClosedUnderExtensions :=
  extension_closed_of_isIso dup _ isIso_dup_iff

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
