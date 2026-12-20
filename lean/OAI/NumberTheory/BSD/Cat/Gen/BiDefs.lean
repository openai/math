module
public import OAI.NumberTheory.BSD.Cat.Tensor

/-!
# Biadditive functors on stages

`p : BiAddFun C D E` has primary map on pairs of arrows. As for tensor
products, `p.left X` fixes X on the left.

`b : Curry C D E` is the same information in terms of additive functors
`b.right Y` and natural transformations. For curried functors the
`left`/`right` slices can conveniently be made to compose definitionally,
without rewriting `map_id` in the other argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage

structure BiAddFun (C D E : Stage) where
  obj : C.Obj → D.Obj → E.Obj
  map {X X' Y Y'} : (X ⟶ₒ X') → (Y ⟶ₒ Y') → (obj X Y ⟶ₒ obj X' Y')
  map_id (X Y) : map X.id Y.id = (obj X Y).id
  map_comp {X X' X'' Y Y' Y''}
      (f' : X' ⟶ₒ X'') (f : X ⟶ₒ X') (g' : Y' ⟶ₒ Y'') (g : Y ⟶ₒ Y') :
    map (f' ∘ₒ f) (g' ∘ₒ g) = map f' g' ∘ₒ map f g
  add_map {X X' Y Y'} (f f' : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    map (f + f') g = map f g + map f' g
  map_add {X X' Y Y'} (f : X ⟶ₒ X') (g g' : Y ⟶ₒ Y') :
    map f (g + g') = map f g + map f g'

structure Curry (C D E : Stage) where
  right : D.Obj → AddFun C E
  map {Y Y'} : (Y ⟶ₒ Y') → (right Y).NatTrans (right Y')
  map_id (Y X) : (map Y.id).app X = ((right Y).obj X).id
  map_comp {Y Y' Y''} (g' : Y' ⟶ₒ Y'') (g : Y ⟶ₒ Y') (X) :
    (map (g' ∘ₒ g)).app X = (map g').app X ∘ₒ (map g).app X
  map_add {Y Y'} (g g' : Y ⟶ₒ Y') (X) :
    (map (g + g')).app X = (map g).app X + (map g').app X

@[implicit_reducible] def biTensor (C : Stage) [C.Tensor] : BiAddFun C C C where
  obj := Obj.tens
  map := Obj.Hom.tens
  map_id := Obj.id_tens_id
  map_comp := Obj.Hom.tens_comp
  add_map := Obj.Hom.add_tens
  map_add := Obj.Hom.tens_add

variable {C D E : Stage}
variable {X X' : C.Obj} {Y Y' : D.Obj}

namespace BiAddFun

attribute [simp] map_id add_map map_add

variable (p : BiAddFun C D E)

@[implicit_reducible] def left (X : C.Obj) : AddFun D E where
  obj := p.obj X
  map := p.map X.id
  map_id := p.map_id X
  map_comp := p.map_comp X.id X.id
  map_add := p.map_add X.id

@[implicit_reducible] def right (Y : D.Obj) : AddFun C E where
  obj X := p.obj X Y
  map f := p.map f Y.id
  map_id X := p.map_id X Y
  map_comp f' f := p.map_comp f' f Y.id Y.id
  map_add f f' := p.add_map f f' Y.id

theorem map_id_comp (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    p.map X'.id g ∘ₒ p.map f Y.id = p.map f g :=
  (p.map_comp X'.id f g Y.id).symm

theorem map_comp_id (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    p.map f Y'.id ∘ₒ p.map X.id g = p.map f g :=
  (p.map_comp f X.id Y'.id g).symm

theorem left_comp_right (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (p.left X').map g ∘ₒ (p.right Y).map f = p.map f g :=
  p.map_id_comp f g

theorem right_comp_left (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (p.right Y').map f ∘ₒ (p.left X).map g = p.map f g :=
  p.map_comp_id f g

@[implicit_reducible] def flip : BiAddFun D C E where
  obj Y X := p.obj X Y
  map g f := p.map f g
  map_id Y X := p.map_id X Y
  map_comp g' g f' f := p.map_comp f' f g' g
  add_map g g' f := p.map_add f g g'
  map_add g f f' := p.add_map f f' g

@[implicit_reducible] def curry : Curry C D E where
  right := p.right
  map g := {
    app := fun X => p.map X.id g
    naturality := fun f => (p.map_id_comp f g).trans (p.map_comp_id f g).symm
  }
  map_id Y X := p.map_id X Y
  map_comp g' g X := p.map_comp X.id X.id g' g
  map_add g g' X := p.map_add X.id g g'

class RExact : Prop where
  left (X : C.Obj) : (p.left X).RExact
  right (Y : D.Obj) : (p.right Y).RExact

class Exact : Prop where
  left (X : C.Obj) : (p.left X).Exact
  right (Y : D.Obj) : (p.right Y).Exact

attribute [instance] RExact.left RExact.right Exact.left Exact.right

instance (priority := low) [p.Exact] : p.RExact where
  left X := (Exact.left (p := p) X).toRExact
  right Y := (Exact.right (p := p) Y).toRExact

@[ext] structure NatTrans (q : BiAddFun C D E) where
  app (X : C.Obj) (Y : D.Obj) : p.obj X Y ⟶ₒ q.obj X Y
  naturality {X X' : C.Obj} {Y Y' : D.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    app X' Y' ∘ₒ p.map f g = q.map f g ∘ₒ app X Y

@[ext] structure NatIso (q : BiAddFun C D E) where
  app (X : C.Obj) (Y : D.Obj) : p.obj X Y ≅ₒ q.obj X Y
  naturality {X X' : C.Obj} {Y Y' : D.Obj} (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (app X' Y').hom ∘ₒ p.map f g = q.map f g ∘ₒ (app X Y).hom

end BiAddFun

namespace Curry

variable (b : Curry C D E)

@[implicit_reducible] def left (X : C.Obj) : AddFun D E where
  obj Y := (b.right Y).obj X
  map g := (b.map g).app X
  map_id Y := b.map_id Y X
  map_comp g' g := b.map_comp g' g X
  map_add g g' := b.map_add g g' X

theorem naturality (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (b.left X').map g ∘ₒ (b.right Y).map f =
    (b.right Y').map f ∘ₒ (b.left X).map g :=
  (b.map g).naturality f

@[implicit_reducible] def flip : Curry D C E where
  right := b.left
  map f := {
    app Y := (b.right Y).map f
    naturality g := (b.naturality f g).symm
  }
  map_id X Y := (b.right Y).map_id X
  map_comp f' f Y := (b.right Y).map_comp f' f
  map_add f f' Y := (b.right Y).map_add f f'

private theorem interchange {Z Z₁ Z₂ Z₃ Z₄ Z₅ : E.Obj} (p : Z₄ ⟶ₒ Z₅) (q : Z ⟶ₒ Z₁)
    {f : Z₂ ⟶ₒ Z₄} {g : Z₁ ⟶ₒ Z₂} {h : Z₃ ⟶ₒ Z₄} {i : Z₁ ⟶ₒ Z₃}
    (e : f ∘ₒ g = h ∘ₒ i) :
    (p ∘ₒ f) ∘ₒ g ∘ₒ q = (p ∘ₒ h) ∘ₒ i ∘ₒ q :=
  congrArg (fun j => p ∘ₒ j ∘ₒ q) e

@[implicit_reducible] def uncurry : BiAddFun C D E where
  obj X Y := (b.right Y).obj X
  map {X X' Y Y'} f g := (b.left X').map g ∘ₒ (b.right Y).map f
  map_id X Y := by rw [AddFun.map_id, AddFun.map_id]; rfl
  map_comp {X X' X'' Y Y' Y''} f' f g' g := by
    rw [AddFun.map_comp, AddFun.map_comp]
    exact interchange ((b.left X'').map g') ((b.right Y).map f) (b.naturality f' g)
  add_map f f' g := by rw [AddFun.map_add]; ext; simp
  map_add f g g' := by rw [AddFun.map_add]; rfl

theorem uncurry_map (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    b.uncurry.map f g = (b.left X').map g ∘ₒ (b.right Y).map f := rfl

theorem uncurry_map' (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    b.uncurry.map f g = (b.right Y').map f ∘ₒ (b.left X).map g :=
  b.naturality f g

theorem uncurry_map_id_left (X : C.Obj) (g : Y ⟶ₒ Y') :
    b.uncurry.map X.id g = (b.left X).map g := by
  rw [uncurry_map, AddFun.map_id]; rfl

theorem uncurry_map_id_right (f : X ⟶ₒ X') (Y : D.Obj) :
    b.uncurry.map f Y.id = (b.right Y).map f := by
  rw [uncurry_map, AddFun.map_id]; rfl

private theorem addFun_eq (F G : AddFun C E)
    (h : F.obj = G.obj) (k : HEq (@F.map) (@G.map)) :
    F = G := by
  cases F; cases G
  cases h; cases k; rfl

theorem uncurry_left (X : C.Obj) : b.uncurry.left X = b.left X := by
  refine addFun_eq _ _ rfl (heq_of_eq ?_)
  funext _ _ g
  exact b.uncurry_map_id_left X g

theorem uncurry_right (Y : D.Obj) : b.uncurry.right Y = b.right Y := by
  refine addFun_eq _ _ rfl (heq_of_eq ?_)
  funext _ _ f
  exact b.uncurry_map_id_right f Y

variable {A : Stage}

@[implicit_reducible] def preRight (F : AddFun A D) : Curry C A E where
  right Y := b.right (F.obj Y)
  map g := b.map (F.map g)
  map_id _ X := by rw [F.map_id]; exact b.map_id _ X
  map_comp _ _ X := by rw [F.map_comp]; exact b.map_comp _ _ X
  map_add _ _ X := by rw [F.map_add]; exact b.map_add _ _ X

@[implicit_reducible] def preLeft (F : AddFun A C) : Curry A D E :=
  (b.flip.preRight F).flip

@[implicit_reducible] def post (F : AddFun E A) : Curry C D A where
  right Y := F.comp (b.right Y)
  map {Y Y'} g := {
    app X := F.map ((b.map g).app X)
    naturality {X X'} f := by
      change F.map ((b.map g).app X') ∘ₒ F.map ((b.right Y).map f) =
        F.map ((b.right Y').map f) ∘ₒ F.map ((b.map g).app X)
      rw [← F.map_comp, ← F.map_comp, (b.map g).naturality]
  }
  map_id Y X := (congrArg F.map (b.map_id Y X)).trans (F.map_id _)
  map_comp g' g X := (congrArg F.map (b.map_comp g' g X)).trans (F.map_comp _ _)
  map_add g g' X := (congrArg F.map (b.map_add g g' X)).trans (F.map_add _ _)

end Curry

end OAI.NumberTheory.ShaFiniteness.Stage
