module

public import OAI.NumberTheory.Langlands.AG.GD.Cart

/-!
# Groupoids over a base
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

structure Nest (G : GD B) where
  space : Space k
  gd : GD space
  base : space ⟶ B
  root : gd.Map G base

variable {S T X Y Z : Nest G}

namespace Nest

structure Hom (X Y : Nest G) where
  obj : X.space ⟶ Y.space
  map : X.gd.Map Y.gd obj
  objs : obj ≫ Y.base = X.base
  arrs : map.arr ≫ Y.root.arr = X.root.arr

attribute [reassoc (attr := simp)] Hom.objs Hom.arrs

instance : Category (Nest G) where
  Hom := Hom
  id _ := ⟨𝟙 _, GD.refl _, rfl, rfl⟩
  comp f g := ⟨_, f.map.trans g.map, by simp,
    by change (_ ≫ _) ≫ _ = _; simp⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] lemma id_obj (X : Nest G) : (𝟙 X : X ⟶ X).obj = 𝟙 _ := rfl
@[simp] lemma id_arr (X : Nest G) : (𝟙 X : X ⟶ X).map.arr = 𝟙 _ := rfl

@[simp] lemma comp_obj (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).obj = f.obj ≫ g.obj := rfl

@[simp] lemma comp_arr (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map.arr = f.map.arr ≫ g.map.arr := rfl

lemma ext {f g : X ⟶ Y} (o : f.obj = g.obj) (a : f.map.arr = g.map.arr) :
    f = g := by
  rcases f with ⟨_,⟨⟩,_⟩
  rcases g with ⟨_,⟨⟩,_⟩
  cases o; cases a; rfl

lemma ext_of_cart {f g : X ⟶ Y} {a : Y ⟶ Z} (c : a.map.Cart)
    (o : f.obj = g.obj) (h : f ≫ a = g ≫ a) : f = g :=
  ext o (c.sq.hom_ext (congrArg (fun b => b.map.arr) h)
    (by rw [GD.Map.square_src, GD.Map.square_src, o]))

end Nest
end Orbit
end OAI.NumberTheory.Langlands.AG
