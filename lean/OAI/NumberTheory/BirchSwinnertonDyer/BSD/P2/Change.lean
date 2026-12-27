module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj

/-!
# Change along an additive functor

For additive `F : P ⥤ Q`, `Obj.change F : Obj P ⥤ Obj Q` preserves
(small enough) limits and colimits. This is by precomposing
observations by precomposition on tests. In particular the coherence
isos `changeComp`, `changeReps`, ... are definitionally reflexive.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Functor

namespace BSD.P2

universe h

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C]

namespace Additive

/-- Precompose additive functors. -/
def pre (F : A ⥤ B) [F.Additive] : (B ⥤+ C) ⥤ (A ⥤+ C) :=
  (additiveFunctor A C).lift
    (AdditiveFunctor.forget _ _ ⋙ (whiskeringLeft _ _ _).obj F)
    (fun G ↦ show (F ⋙ G.obj).Additive from inferInstance)

instance (F : A ⥤ B) [F.Additive] : (pre (C := C) F).Additive := by
  unfold pre
  infer_instance

variable {F G H : A ⥤ B} [F.Additive] [G.Additive] [H.Additive]

def preNat (f : F ⟶ G) : pre (C := C) F ⟶ pre G where
  app X := ⟨whiskerRight f X.obj⟩
  naturality _ _ g := by
    ext a
    exact (g.hom.naturality (f.app a)).symm


@[simp]
lemma preNat_id : preNat (C := C) (𝟙 F) = 𝟙 _ := by
  ext X a; exact X.obj.map_id _

@[simp]
lemma preNat_comp (f : F ⟶ G) (g : G ⟶ H) :
    preNat (C := C) (f ≫ g) = preNat f ≫ preNat g := by
  ext X a; exact X.obj.map_comp _ _

lemma preNat_add (f g : F ⟶ G) : preNat (C := C) (f + g) = preNat f + preNat g := by
  ext X a; exact X.obj.map_add


instance (F : A ⥤ B) [F.Additive] (J : Type*) [Category* J] [HasLimitsOfShape J C] :
    PreservesLimitsOfShape J (pre (C := C) F) := by
  let : PreservesLimitsOfShape J (pre F ⋙ AdditiveFunctor.forget A C) :=
    inferInstanceAs (PreservesLimitsOfShape J
      (AdditiveFunctor.forget _ _ ⋙ (whiskeringLeft _ _ C).obj F))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (AdditiveFunctor.forget A C)

instance (F : A ⥤ B) [F.Additive] [HasFiniteLimits C] :
    PreservesFiniteLimits (pre (C := C) F) := ⟨fun _ ↦ inferInstance⟩

instance (F : A ⥤ B) [F.Additive] (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (pre (C := C) F) := by
  let : PreservesColimitsOfShape J (pre F ⋙ AdditiveFunctor.forget A C) :=
    inferInstanceAs (PreservesColimitsOfShape J
      (AdditiveFunctor.forget _ _ ⋙ (whiskeringLeft _ _ C).obj F))
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (AdditiveFunctor.forget A C)

instance (F : A ⥤ B) [F.Additive] [HasFiniteColimits C] :
    PreservesFiniteColimits (pre (C := C) F) := ⟨fun _ ↦ inferInstance⟩

end Additive

variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]

namespace TestAb

abbrev restrict (F : P ⥤ Q) [F.Additive] : TestAb Q ⥤ TestAb P :=
  Additive.pre F

end TestAb

namespace Obj

variable (F : P ⥤ Q) [F.Additive]

def change : Obj P ⥤ Obj Q :=
  Additive.pre (TestAb.restrict F)

@[simp]
lemma change_obj (X : Obj P) :
    ((change F).obj X).obj = TestAb.restrict F ⋙ X.obj := rfl

@[simp]
lemma change_map {X Y : Obj P} (f : X ⟶ Y) :
    ((change F).map f).hom = whiskerLeft (TestAb.restrict F) f.hom := rfl

def changeEval (T : TestAb Q) :
    change F ⋙ eval T ≅ eval ((TestAb.restrict F).obj T) := Iso.refl _

def changeReps : reps P ⋙ change F ≅ F ⋙ reps Q := Iso.refl _

def changeComp (G : Q ⥤ R) [G.Additive] :
    change (F ⋙ G) ≅ change F ⋙ change G := Iso.refl _

variable (P) in
def changeId : change (𝟭 P) ≅ 𝟭 (Obj P) := Iso.refl _


instance : (change F).Additive := by unfold change; infer_instance

instance (J : Type*) [Category* J] [HasLimitsOfShape J AddCommGrpCat.{h}] :
    PreservesLimitsOfShape J (change F) := by unfold change; infer_instance

instance : PreservesFiniteLimits (change F) := by unfold change; infer_instance

instance : PreservesLimitsOfSize.{h,h} (change F) := ⟨by intros; infer_instance⟩

instance (J : Type*) [Category* J] [HasColimitsOfShape J AddCommGrpCat.{h}] :
    PreservesColimitsOfShape J (change F) := by unfold change; infer_instance

instance : PreservesFiniteColimits (change F) := by unfold change; infer_instance

instance : PreservesColimitsOfSize.{h,h} (change F) := ⟨by intros; infer_instance⟩

variable {F}
variable {G H : P ⥤ Q} [G.Additive] [H.Additive]

def changeNat (f : F ⟶ G) : change F ⟶ change G :=
  Additive.preNat (Additive.preNat f)

lemma changeNat_app (f : F ⟶ G) (X : Obj P) (T : TestAb Q) :
    ((changeNat f).app X).hom.app T =
      X.obj.map ((Additive.preNat f).app T) := rfl

@[simp]
lemma changeNat_id : changeNat (𝟙 F) = 𝟙 _ := by simp [change, changeNat]

@[simp]
lemma changeNat_comp (f : F ⟶ G) (g : G ⟶ H) :
    changeNat (f ≫ g) = changeNat f ≫ changeNat g := by simp [change, changeNat]

lemma changeNat_add (f g : F ⟶ G) : changeNat (f + g) = changeNat f + changeNat g := by
  simp [change, changeNat, Additive.preNat_add]


@[reassoc]
lemma changeNat_reps (f : F ⟶ G) (X : P) :
    (changeNat f).app ((reps P).obj X) ≫ (changeReps G).hom.app X =
      (changeReps F).hom.app X ≫ (reps Q).map (f.app X) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

@[simps]
def changeIso (e : F ≅ G) : change F ≅ change G where
  hom := changeNat e.hom
  inv := changeNat e.inv
  hom_inv_id := by rw [← changeNat_comp, e.hom_inv_id, changeNat_id]
  inv_hom_id := by rw [← changeNat_comp, e.inv_hom_id, changeNat_id]

instance (f : F ⟶ G) [IsIso f] : IsIso (changeNat f) :=
  inferInstanceAs (IsIso (changeIso (asIso f)).hom)

end Obj

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
