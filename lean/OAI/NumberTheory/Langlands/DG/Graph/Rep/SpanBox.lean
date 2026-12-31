module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox

/-! # Span: Box -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.DG.Graph.Rep
open CategoryTheory

variable {G H J : Graph}
  {C : Type*} [Category* C] [Preadditive C]

def additive (x y : G.Rep C) :
    AddSubgroup ((i : G.Obj) → (x.obj i ⟶ y.obj i)) where
  carrier := {f | ∀ {i j} (e : G.edge i j), x.map e ≫ f j = f i ≫ y.map e}
  add_mem' := by
    intro f g hf hg i j e
    simp only [Pi.add_apply, Preadditive.comp_add, Preadditive.add_comp,
      hf e, hg e]
  neg_mem' := by
    intro f hf i j e
    simp only [Pi.neg_apply, Preadditive.neg_comp, Preadditive.comp_neg, hf e]
  zero_mem' := by
    intro i j e
    simp

def additiveEq (x y : G.Rep C) :
    (x ⟶ y) ≃ additive x y where
  toFun f := ⟨f.app, f.naturality⟩
  invFun f := ⟨f.val,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Preadditive (G.Rep C) where
  homGroup x y := (additiveEq x y).addCommGroup
  add_comp _ _ _ f g h := hom_ext fun i =>
    Preadditive.add_comp _ _ _ (f.app i) (g.app i) (h.app i)
  comp_add _ _ _ f g h := hom_ext fun i =>
    Preadditive.comp_add _ _ _ (f.app i) (g.app i) (h.app i)


instance (i : G.Obj) : (atObj (C := C) i).Additive where
  map_add := rfl

variable {x : (G.box J).Rep C} {u : Map H G}

theorem resolves_box (hx : x.Quiet) (r : (x.curry hx).Resolves u) :
    x.Resolves (u.box (.id _)) := by
  choose c p hp using r.cover
  let v := u.box (Map.id J)
  let y := x.pre v
  have full {i k} {f : (x.curry hx).obj (u.obj i) ⟶ (x.curry hx).obj (u.obj k)}
      (h : (x.curry hx).Span f) (j) :
      y.Span (i := (i,j)) (j := (k,j)) (f.app j) :=
    Span.of_pre (Graph.row H J j) ((r.full h).post (atObj j))
  apply x.resolves_of v (fun ij => (c ij.1, ij.2)) (fun ij => (atObj ij.2).mapIso (p ij.1))
  · exact fun ij => Span.of_pre (Graph.row G J ij.2) ((hp ij.1).post (atObj ij.2))
  · exact fun ij => full (hp _) ij.2
  · intro _ _ e
    cases e with
    | @horizontal i k e j =>
      exact full ((hp i).comp ((Span.edge e).comp ((hp k).inv (p k)))) j
    | @vertical i j k e =>
      have he : x.map (.vertical i e) ≫ (p i).inv.app k =
          (p i).inv.app j ≫ y.map (.vertical (c i) e) :=
        (p i).inv.naturality e
      change y.Span (i := (c i,j)) (j := (c i,k))
        ((p i).hom.app j ≫ x.map _ ≫ (p i).inv.app k)
      erw [he, ← Category.assoc, ← comp_app, Iso.hom_inv_id, id_app, Category.id_comp]
      exact .edge _

end OAI.NumberTheory.Langlands.DG.Graph.Rep
