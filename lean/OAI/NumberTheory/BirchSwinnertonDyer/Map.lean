module

public import OAI.NumberTheory.BirchSwinnertonDyer.Extension

/-!
# Functoriality of ind- and pro-categories

The action on functors is `Ind.map`/`Pro.map`. This file gives its
compatibility with the embedding of constants, the action on natural
transformations and the comparison isomorphisms for identity and
composition, all determined by their restrictions to constants.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe v u u' u''

variable {C : Type u} {D : Type u'} {E : Type u''}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

/-- Apply a functor to ind-objects. -/
protected def map (F : C ⥤ D) : Ind C ⥤ Ind D :=
  extension (F ⋙ Ind.yoneda)

instance (F : C ⥤ D) : PreservesFilteredColimits (Ind.map F) :=
  inferInstanceAs (PreservesFilteredColimits (extension _))

/-- Compatibility with the embedding of constants. -/
def yonedaCompMapIso (F : C ⥤ D) : Ind.yoneda ⋙ Ind.map F ≅ F ⋙ Ind.yoneda :=
  yonedaCompExtensionIso _

/-- Compatibility with the embedding of constants -- explicit object form. -/
@[expose]
def mapConstIso (F : C ⥤ D) (A : C) :
    (Ind.map F).obj (Ind.yoneda.obj A) ≅ Ind.yoneda.obj (F.obj A) :=
  (yonedaCompMapIso F).app A

@[reassoc]
theorem mapConstIso_hom_naturality (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    (Ind.map F).map (Ind.yoneda.map f) ≫ (mapConstIso F B).hom =
      (mapConstIso F A).hom ≫ Ind.yoneda.map (F.map f) :=
  (yonedaCompMapIso F).hom.naturality f

@[reassoc]
theorem mapConstIso_inv_naturality (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    Ind.yoneda.map (F.map f) ≫ (mapConstIso F B).inv =
      (mapConstIso F A).inv ≫ (Ind.map F).map (Ind.yoneda.map f) :=
  (yonedaCompMapIso F).inv.naturality f

theorem map_map_yoneda (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    (Ind.map F).map (Ind.yoneda.map f) =
      (mapConstIso F A).hom ≫ Ind.yoneda.map (F.map f) ≫ (mapConstIso F B).inv := by
  rw [← mapConstIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Apply a natural transformation to ind-objects. -/
def mapNatTrans {F G : C ⥤ D} (τ : F ⟶ G) : Ind.map F ⟶ Ind.map G :=
  liftNatTrans ((yonedaCompMapIso F).hom ≫ Functor.whiskerRight τ Ind.yoneda ≫
    (yonedaCompMapIso G).inv)

@[simp]
theorem mapNatTrans_yoneda {F G : C ⥤ D} (τ : F ⟶ G) (A : C) :
    (mapNatTrans τ).app (Ind.yoneda.obj A) =
      (mapConstIso F A).hom ≫ Ind.yoneda.map (τ.app A) ≫ (mapConstIso G A).inv := by
  rw [mapNatTrans, liftNatTrans_app]
  rfl

@[simp]
theorem mapNatTrans_id (F : C ⥤ D) : mapNatTrans (𝟙 F) = 𝟙 _ := by
  apply natTrans_ext
  simp

@[reassoc]
theorem mapNatTrans_comp {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    mapNatTrans (τ ≫ υ) = mapNatTrans τ ≫ mapNatTrans υ := by
  apply natTrans_ext
  simp

variable (C D) in
/-- Action on the functor category. -/
@[expose, simps]
def mapFunctor : (C ⥤ D) ⥤ (Ind C ⥤ Ind D) where
  obj := Ind.map
  map := mapNatTrans
  map_id := mapNatTrans_id
  map_comp := mapNatTrans_comp

instance {F G : C ⥤ D} (τ : F ⟶ G) [IsIso τ] : IsIso (mapNatTrans τ) :=
  inferInstanceAs (IsIso ((mapFunctor C D).map τ))

/-- Apply a natural isomorphism to ind-objects. -/
@[expose, simps!]
def mapNatIso {F G : C ⥤ D} (e : F ≅ G) : Ind.map F ≅ Ind.map G :=
  (mapFunctor C D).mapIso e

variable (C) in
/-- Comparison at the identity functor. -/
def mapIdIso : Ind.map (𝟭 C) ≅ 𝟭 (Ind C) :=
  liftNatIso (yonedaCompMapIso (𝟭 C))

theorem mapIdIso_hom_yoneda (A : C) :
    (mapIdIso C).hom.app (Ind.yoneda.obj A) = (mapConstIso (𝟭 C) A).hom := by
  rw [mapIdIso, liftNatIso_hom_app]
  rfl

theorem mapIdIso_inv_yoneda (A : C) :
    (mapIdIso C).inv.app (Ind.yoneda.obj A) = (mapConstIso (𝟭 C) A).inv := by
  rw [mapIdIso, liftNatIso_inv_app]
  rfl

variable (F : C ⥤ D) (G : D ⥤ E)

/-- Comparison at a composite functor. -/
def mapCompIso : Ind.map (F ⋙ G) ≅ Ind.map F ⋙ Ind.map G :=
  liftNatIso (
    yonedaCompMapIso (F ⋙ G) ≪≫
    Functor.isoWhiskerLeft F (yonedaCompMapIso G).symm ≪≫
    Functor.isoWhiskerRight (yonedaCompMapIso F).symm (Ind.map G))

theorem mapCompIso_hom_yoneda (A : C) :
    (mapCompIso F G).hom.app (Ind.yoneda.obj A) =
      (mapConstIso (F ⋙ G) A).hom ≫ (mapConstIso G (F.obj A)).inv ≫
        (Ind.map G).map (mapConstIso F A).inv := by
  rw [mapCompIso, liftNatIso_hom_app]
  rfl

theorem mapCompIso_inv_yoneda (A : C) :
    (mapCompIso F G).inv.app (Ind.yoneda.obj A) =
      (Ind.map G).map (mapConstIso F A).hom ≫ (mapConstIso G (F.obj A)).hom ≫
        (mapConstIso (F ⋙ G) A).inv := by
  rw [mapCompIso, liftNatIso_inv_app]
  exact Category.assoc _ _ _

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro

/-- Apply a functor to pro-objects. -/
protected def map (F : C ⥤ D) : Pro C ⥤ Pro D :=
  extension (F ⋙ Pro.const)

instance (F : C ⥤ D) : PreservesCofilteredLimits (Pro.map F) :=
  inferInstanceAs (PreservesCofilteredLimits (extension _))

/-- Compatibility with the embedding of constants. -/
def constCompMapIso (F : C ⥤ D) : Pro.const ⋙ Pro.map F ≅ F ⋙ Pro.const :=
  constCompExtensionIso _

/-- Compatibility with the embedding of constants -- explicit object form. -/
@[expose]
def mapConstIso (F : C ⥤ D) (A : C) :
    (Pro.map F).obj (Pro.const.obj A) ≅ Pro.const.obj (F.obj A) :=
  (constCompMapIso F).app A

@[reassoc]
theorem mapConstIso_hom_naturality (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    (Pro.map F).map (Pro.const.map f) ≫ (mapConstIso F B).hom =
      (mapConstIso F A).hom ≫ Pro.const.map (F.map f) :=
  (constCompMapIso F).hom.naturality f

@[reassoc]
theorem mapConstIso_inv_naturality (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    Pro.const.map (F.map f) ≫ (mapConstIso F B).inv =
      (mapConstIso F A).inv ≫ (Pro.map F).map (Pro.const.map f) :=
  (constCompMapIso F).inv.naturality f

theorem map_map_const (F : C ⥤ D) {A B : C} (f : A ⟶ B) :
    (Pro.map F).map (Pro.const.map f) =
      (mapConstIso F A).hom ≫ Pro.const.map (F.map f) ≫ (mapConstIso F B).inv := by
  rw [← mapConstIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Apply a natural transformation to pro-objects. -/
def mapNatTrans {F G : C ⥤ D} (τ : F ⟶ G) : Pro.map F ⟶ Pro.map G :=
  liftNatTrans ((constCompMapIso F).hom ≫ Functor.whiskerRight τ Pro.const ≫
    (constCompMapIso G).inv)

@[simp]
theorem mapNatTrans_const {F G : C ⥤ D} (τ : F ⟶ G) (A : C) :
    (mapNatTrans τ).app (Pro.const.obj A) =
      (mapConstIso F A).hom ≫ Pro.const.map (τ.app A) ≫ (mapConstIso G A).inv := by
  rw [mapNatTrans, liftNatTrans_app]
  rfl

@[simp]
theorem mapNatTrans_id (F : C ⥤ D) : mapNatTrans (𝟙 F) = 𝟙 _ := by
  apply natTrans_ext
  simp

@[reassoc]
theorem mapNatTrans_comp {F G H : C ⥤ D} (τ : F ⟶ G) (υ : G ⟶ H) :
    mapNatTrans (τ ≫ υ) = mapNatTrans τ ≫ mapNatTrans υ := by
  apply natTrans_ext
  simp

variable (C D) in
/-- Action on the functor category. -/
@[expose, simps]
def mapFunctor : (C ⥤ D) ⥤ (Pro C ⥤ Pro D) where
  obj := Pro.map
  map := mapNatTrans
  map_id := mapNatTrans_id
  map_comp := mapNatTrans_comp

instance {F G : C ⥤ D} (τ : F ⟶ G) [IsIso τ] : IsIso (mapNatTrans τ) :=
  inferInstanceAs (IsIso ((mapFunctor C D).map τ))

/-- Apply a natural isomorphism to pro-objects. -/
@[expose, simps!]
def mapNatIso {F G : C ⥤ D} (e : F ≅ G) : Pro.map F ≅ Pro.map G :=
  (mapFunctor C D).mapIso e

variable (C) in
/-- Comparison at the identity functor. -/
def mapIdIso : Pro.map (𝟭 C) ≅ 𝟭 (Pro C) :=
  liftNatIso (constCompMapIso (𝟭 C))

theorem mapIdIso_hom_const (A : C) :
    (mapIdIso C).hom.app (Pro.const.obj A) = (mapConstIso (𝟭 C) A).hom := by
  rw [mapIdIso, liftNatIso_hom_app]
  rfl

theorem mapIdIso_inv_const (A : C) :
    (mapIdIso C).inv.app (Pro.const.obj A) = (mapConstIso (𝟭 C) A).inv := by
  rw [mapIdIso, liftNatIso_inv_app]
  rfl

variable (F : C ⥤ D) (G : D ⥤ E)

/-- Comparison at a composite functor. -/
def mapCompIso : Pro.map (F ⋙ G) ≅ Pro.map F ⋙ Pro.map G :=
  liftNatIso (
    constCompMapIso (F ⋙ G) ≪≫
    Functor.isoWhiskerLeft F (constCompMapIso G).symm ≪≫
    Functor.isoWhiskerRight (constCompMapIso F).symm (Pro.map G))

theorem mapCompIso_hom_const (A : C) :
    (mapCompIso F G).hom.app (Pro.const.obj A) =
      (mapConstIso (F ⋙ G) A).hom ≫ (mapConstIso G (F.obj A)).inv ≫
        (Pro.map G).map (mapConstIso F A).inv := by
  rw [mapCompIso, liftNatIso_hom_app]
  rfl

theorem mapCompIso_inv_const (A : C) :
    (mapCompIso F G).inv.app (Pro.const.obj A) =
      (Pro.map G).map (mapConstIso F A).hom ≫ (mapConstIso G (F.obj A)).hom ≫
        (mapConstIso (F ⋙ G) A).inv := by
  rw [mapCompIso, liftNatIso_inv_app]
  exact Category.assoc _ _ _

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
