module
public import OAI.NumberTheory.BSD.Cat.Seed
public import OAI.NumberTheory.BSD.Cat.FunDefs
public import OAI.NumberTheory.BSD.Cat.Compose

/-!
# Extensions from additive generators

`M.Extension N` packages an additive functor `F` along with a natural
isomorphism `F ∘ M ≅ N`. Using `AddFun.Link` directly makes for terse
transport of subobjects and morphisms.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.Model

variable {S : AddSeed} {C D : Stage} (M : S.Model C)

/-- Postcompose model `M` with stage functor `F`. -/
@[implicit_reducible] def post (F : Stage.AddFun C D) : S.Model D where
  obj X := F.obj (M.obj X)
  map f := F.map (M.map f)
  map_id X := by rw [M.map_id, F.map_id]
  map_comp f g := by rw [M.map_comp, F.map_comp]
  map_add f g := by rw [M.map_add, F.map_add]

theorem post_obj (F : Stage.AddFun C D) (X : S.Obj) :
    (M.post F).obj X = F.obj (M.obj X) := rfl

theorem post_map (F : Stage.AddFun C D) {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (M.post F).map f = F.map (M.map f) := rfl

structure Extension (N : S.Model D) where
  F : Stage.AddFun C D
  link (X : S.Obj) : F.Link (M.obj X) (N.obj X)
  rel {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (link X).relHom (link Y) (M.map f) (N.map f)

@[ext] structure NatTrans (N : S.Model C) where
  app (X : S.Obj) : M.obj X ⟶ₒ N.obj X
  naturality {X Y : S.Obj} (f : X ⟶ₚ Y) :
    app Y ∘ₒ M.map f = N.map f ∘ₒ app X

@[ext] structure NatIso (N : S.Model C) where
  app (X : S.Obj) : M.obj X ≅ₒ N.obj X
  naturality {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (app Y).hom ∘ₒ M.map f = N.map f ∘ₒ (app X).hom

end OAI.NumberTheory.ShaFiniteness.AddSeed.Model

namespace OAI.NumberTheory.ShaFiniteness.AddSeed.AddFun

variable {S T : AddSeed} (F : S.AddFun T)

@[ext] structure NatTrans (G : S.AddFun T) where
  app (X : S.Obj) : F.obj X ⟶ₚ G.obj X
  naturality {X Y : S.Obj} (f : X ⟶ₚ Y) :
    app Y ∘ₚ F.map f = G.map f ∘ₚ app X

@[ext] structure NatIso (G : S.AddFun T) where
  app (X : S.Obj) : F.obj X ≅ₚ G.obj X
  naturality {X Y : S.Obj} (f : X ⟶ₚ Y) :
    (app Y).hom ∘ₚ F.map f = G.map f ∘ₚ (app X).hom

end OAI.NumberTheory.ShaFiniteness.AddSeed.AddFun

namespace OAI.NumberTheory.ShaFiniteness

variable {C D : Stage}

@[implicit_reducible] def Stage.AddFun.toModel (F : Stage.AddFun C D) : C.toAddSeed.Model D where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp
  map_add := F.map_add

@[implicit_reducible] def AddSeed.Model.toStage (M : C.toAddSeed.Model D) : Stage.AddFun C D where
  obj := M.obj
  map := M.map
  map_id := M.map_id
  map_comp := M.map_comp
  map_add := M.map_add

end OAI.NumberTheory.ShaFiniteness
