module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.BimodBasic

/-! Square-zero extension of a category by a bimodule. -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe w v u

namespace BSD.Bimod

variable {C : Type u} [Category.{v} C] [Preadditive C] (B : Bimod.{w} C)

structure Delta (B : Bimod C) where
  obj : C

instance : Category B.Delta where
  Hom X Y := (X.obj ⟶ Y.obj) × B.Hom X.obj Y.obj
  id _ := (𝟙 _, 0)
  comp f g := (f.1 ≫ g.1, B.post f.2 g.1 + B.pre f.1 g.2)
  comp_id _ := Prod.ext (Category.comp_id _) (by simp)
  id_comp _ := Prod.ext (Category.id_comp _) (by simp)
  assoc _ _ _ := Prod.ext (Category.assoc ..) (by simp [add_assoc])

instance : Preadditive B.Delta where
  homGroup _ _ := Prod.instAddCommGroup
  add_comp := by
    intros
    refine Prod.ext (Preadditive.add_comp ..) ?_
    show B.post (_ + _) _ + B.pre (_ + _) _ = (_ + _) + (_ + _)
    rw [add_post, add_pre, add_add_add_comm]
  comp_add := by
    intros
    refine Prod.ext (Preadditive.comp_add ..) ?_
    show B.post _ (_ + _) + B.pre _ (_ + _) = (_ + _) + (_ + _)
    rw [post_add, pre_add, add_add_add_comm]

@[instance_reducible] def proj : B.Delta ⥤ C where
  obj := Delta.obj
  map f := f.1

instance : B.proj.Additive where
  map_add := by intros; rfl

@[instance_reducible] def inc : C ⥤ B.Delta where
  obj X := ⟨X⟩
  map f := (f,0)
  map_comp := by
    intros
    refine Prod.ext rfl ?_
    show 0 = B.post 0 _ + B.pre _ 0
    simp

instance : B.inc.Additive where
  map_add := by intros; exact Prod.ext rfl (add_zero _).symm

instance : B.inc.Faithful where
  map_injective := fun h => congrArg Prod.fst h

@[simp] theorem inc_proj : B.inc ⋙ B.proj = 𝟭 _ := rfl

variable {X Y Z W : C}

def edge : B.Hom X Y →+ (B.inc.obj X ⟶ B.inc.obj Y) where
  toFun a := (0,a)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

theorem edge_injective : Function.Injective (B.edge (X := X) (Y := Y)) :=
  fun _ _ h => congrArg Prod.snd h

@[simp] theorem edge_pre (f : X ⟶ Y) (a : B.Hom Y Z) :
    B.edge (B.pre f a) = B.inc.map f ≫ B.edge a := by
  refine Prod.ext (Limits.comp_zero.symm) ?_
  show B.pre f a = B.post (0 : B.Hom X Y) (0 : Y ⟶ Z) + B.pre f a
  simp

@[simp] theorem edge_post (a : B.Hom X Y) (f : Y ⟶ Z) :
    B.edge (B.post a f) = B.edge a ≫ B.inc.map f := by
  refine Prod.ext (Limits.zero_comp.symm) ?_
  show B.post a f = B.post a f + B.pre (0 : X ⟶ Y) (0 : B.Hom Y Z)
  simp

@[reassoc (attr := simp)] theorem edge_edge (a : B.Hom X Y) (b : B.Hom Y Z) :
    B.edge a ≫ B.edge b = 0 := by
  refine Prod.ext Limits.zero_comp ?_
  show B.post a (0 : Y ⟶ Z) + B.pre (0 : X ⟶ Y) b = (0 : B.Hom X Z)
  simp

theorem square_iff (a : B.Hom W Y) (b : B.Hom X Z) (f : W ⟶ X) (g : Y ⟶ Z) :
    B.Square a b f g ↔ B.edge a ≫ B.inc.map g = B.inc.map f ≫ B.edge b := by
  rw [← edge_post, ← edge_pre, B.edge_injective.eq_iff]
  rfl

def action : (B.forget ⋙ B.inc) ⟶ (B.forget ⋙ B.inc) where
  app Q := B.edge Q.act
  naturality _ _ f := ((B.square_iff ..).mp (B.equivar f)).symm

end BSD.Bimod

end OAI.NumberTheory.BirchSwinnertonDyer
