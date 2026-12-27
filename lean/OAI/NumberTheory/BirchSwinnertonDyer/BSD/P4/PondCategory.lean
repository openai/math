module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBase

/-!
# Additive functoriality of pond systems

Postcomposition, evaluation, lifting to full subcategories.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open CategoryTheory

universe v u
variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
    {E : Type*} [Category* E]

/-- Full subcategory, with definitionally the same arrows. -/
structure OnObj {A : Type*} (P : A → Prop) where
  obj : A
  property : P obj

namespace OnObj
variable (P : C → Prop)

instance : Category (OnObj P) where
  Hom X Y := X.obj ⟶ Y.obj
  id X := 𝟙 X.obj
  comp {X Y Z} f g := (show X.obj ⟶ Y.obj from f) ≫ (show Y.obj ⟶ Z.obj from g)
  id_comp {X Y} f := Category.id_comp (show X.obj ⟶ Y.obj from f)
  comp_id {X Y} f := Category.comp_id (show X.obj ⟶ Y.obj from f)
  assoc {X Y Z W} f g h := Category.assoc (show X.obj ⟶ Y.obj from f)
    (show Y.obj ⟶ Z.obj from g) (show Z.obj ⟶ W.obj from h)

@[instance_reducible]
def forget : OnObj P ⥤ C where
  obj X := X.obj
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev hom {P : C → Prop} {X Y : OnObj P} (f : X ⟶ Y) : X.obj ⟶ Y.obj := f

instance : (forget P).Faithful where map_injective h := h
instance : (forget P).Full where map_surjective f := ⟨f,rfl⟩

@[instance_reducible]
def lift (F : D ⥤ C) (h : ∀ X, P (F.obj X)) : D ⥤ OnObj P where
  obj X := ⟨_,h X⟩
  map f := F.map f
  map_id X := F.map_id X
  map_comp f g := F.map_comp f g

lemma lift_forget (F : D ⥤ C) (h) : lift P F h ⋙ forget P = F := rfl

variable [Preadditive C]

instance : Preadditive (OnObj P) where
  homGroup X Y := inferInstanceAs <| AddCommGroup (X.obj ⟶ Y.obj)
  add_comp X Y Z _ _ _ := Preadditive.add_comp X.obj Y.obj Z.obj _ _ _
  comp_add X Y Z _ _ _ := Preadditive.comp_add X.obj Y.obj Z.obj _ _ _

instance : (forget P).Additive where map_add := rfl

instance [Preadditive D] (F : D ⥤ C) [F.Additive] (h) : (lift P F h).Additive where
  map_add := F.map_add ..

end OnObj

open P3.Stars Slice

namespace Pond
variable {ι M : Type} [DecidableEq ι]
    {p : Aster ι Unit → Prop} {W : M → Window}
    {X Y : Pond p W C}

@[instance_reducible]
def evaluation (p : Aster ι Unit → Prop) (W : M → Window)
    (C : Type*) [Category* C] (a : Test p) : Pond p W C ⥤ C where
  obj X := X.obj a
  map f := f.app a
  map_id _ := rfl
  map_comp _ _ := rfl

@[instance_reducible]
def post (p : Aster ι Unit → Prop) (W : M → Window)
    (F : C ⥤ D) : Pond p W C ⥤ Pond p W D where
  obj X := X.map F
  map f := f.map F
  map_id _ := hom_ext fun _ => F.map_id _
  map_comp _ _ := hom_ext fun _ => F.map_comp _ _

lemma post_comp (F : C ⥤ D) (G : D ⥤ E) :
    post p W (F ⋙ G) = post p W F ⋙ post p W G := rfl

@[instance_reducible]
def Hom.ofNat (X : Pond p W C) {F G : C ⥤ D} (τ : F ⟶ G) :
    X.map F ⟶ X.map G where
  app a := τ.app (X.obj a)
  naturality e := by
    rw [← map_step,← map_step]
    exact τ.naturality (X.step e)

@[instance_reducible]
def postNat (p : Aster ι Unit → Prop) (W : M → Window)
    {F G : C ⥤ D} (τ : F ⟶ G) : post p W F ⟶ post p W G where
  app X := Hom.ofNat X τ
  naturality _ _ f := hom_ext fun a => τ.naturality (f.app a)

section
variable [Preadditive C]

section
local instance : Zero (X ⟶ Y) where
  zero := ⟨fun _ => 0,by intros; rw [Limits.comp_zero,Limits.zero_comp]⟩

local instance : Add (X ⟶ Y) where
  add f g := ⟨fun a => f.app a + g.app a,by intros; rw [Preadditive.comp_add,
    Preadditive.add_comp,f.naturality,g.naturality]⟩

local instance : Neg (X ⟶ Y) where
  neg f := ⟨fun a => -f.app a,by intros; rw [Preadditive.comp_neg,
    Preadditive.neg_comp,f.naturality]⟩

instance : Preadditive (Pond p W C) where
  homGroup _ _ := {
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add f := hom_ext fun a => zero_add (f.app a)
    add_zero f := hom_ext fun a => add_zero (f.app a)
    add_assoc f g h := hom_ext fun a => add_assoc (f.app a) (g.app a) (h.app a)
    neg_add_cancel f := hom_ext fun a => neg_add_cancel (f.app a)
    add_comm f g := hom_ext fun a => add_comm (f.app a) (g.app a)
  }
  add_comp _ _ _ f g h := hom_ext fun a => Preadditive.add_comp _ _ _ (f.app a) (g.app a) (h.app a)
  comp_add _ _ _ f g h := hom_ext fun a => Preadditive.comp_add _ _ _ (f.app a) (g.app a) (h.app a)
end

instance (a) : (evaluation p W C a).Additive where map_add := rfl

instance [Preadditive D] (F : C ⥤ D) [F.Additive] :
    (post p W F).Additive where map_add := hom_ext fun _ => F.map_add ..

@[simp] lemma zero_app (a) : (0 : X ⟶ Y).app a = 0 := rfl
@[simp] lemma add_app (f g : X ⟶ Y) (a) : (f + g).app a = f.app a + g.app a := rfl
@[simp] lemma neg_app (f : X ⟶ Y) (a) : (-f).app a = -f.app a := rfl
@[simp] lemma sub_app (f g : X ⟶ Y) (a) : (f - g).app a = f.app a - g.app a :=
  (evaluation p W C a).map_sub

lemma sum_app {I : Type*} (t : Finset I) (f : I → (X ⟶ Y)) (a) :
    (∑ i ∈ t, f i).app a = ∑ i ∈ t, (f i).app a :=
  (evaluation p W C a).map_sum ..

end

variable (P : C → Prop)

@[instance_reducible]
def liftFull (X : Pond p W C) (P : C → Prop) (h : ∀ a, P (X.obj a)) :
    Pond p W (OnObj P) where
  obj a := ⟨_,h a⟩
  arr k := X.arr k
  cut := X.cut
  inv l := X.inv l
  remove m _ _ _ _ k := X.remove m k

lemma liftFull_map (h) : (X.liftFull P h).map (OnObj.forget P) = X := rfl

lemma liftFull_step (h) {a b} (e : Step p W a b) :
    OnObj.hom ((X.liftFull P h).step e) = X.step e := by cases e <;> rfl

lemma Laws.liftFull [Preadditive C] (l : X.Laws) (h) : (X.liftFull P h).Laws where
  arr_refl a := l.arr_refl a
  arr_trans f g := l.arr_trans f g
  cut_empty a := l.cut_empty a
  cut_univ a := l.cut_univ a
  cut_inter f g := l.cut_inter f g
  cut_compl f := l.cut_compl f
  support f g := l.support f g
  arr_cut f _ g := l.arr_cut f g
  arr_inv f := l.arr_inv f
  inv_arr f := l.inv_arr f
  section_remove m _ _ _ _ f := l.section_remove m f
  remove_arr m _ _ _ _ _ _ a b f g := l.remove_arr m a b f g
  remove_cut m _ _ _ _ f _ g := l.remove_cut m f g
  remove_comm m n _ _ _ _ _ _ _ _ a b f g := l.remove_comm m n a b f g

@[instance_reducible]
def Hom.liftFull (f : X ⟶ Y) (h k) : X.liftFull P h ⟶ Y.liftFull P k where
  app := f.app
  naturality e := by have g := f.naturality e; cases e <;> exact g

@[instance_reducible]
def liftFullFunctor (F : E ⥤ Pond p W C) (h : ∀ i a, P ((F.obj i).obj a)) :
    E ⥤ Pond p W (OnObj P) where
  obj i := (F.obj i).liftFull P (h i)
  map f := (F.map f).liftFull P _ _
  map_id i := hom_ext fun a => congrArg (fun f => f.app a) (F.map_id i)
  map_comp f g := hom_ext fun a => congrArg (fun t => t.app a) (F.map_comp f g)

lemma liftFullFunctor_comp (F : E ⥤ Pond p W C) (h) :
    liftFullFunctor P F h ⋙ post p W (OnObj.forget P) = F := rfl

instance [Preadditive E] [Preadditive C] (F : E ⥤ Pond p W C) [F.Additive] (h) :
    (liftFullFunctor P F h).Additive where
  map_add {_ _ f g} := hom_ext fun a => congrArg (fun t => t.app a) (F.map_add (f := f) (g := g))

end Pond
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
