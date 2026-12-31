module

public import OAI.NumberTheory.Langlands.AG.Orbit.Nest
public import OAI.NumberTheory.Langlands.AG.GD.Action.ActionPull

/-!
# Regard actions as probes over a groupoid
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Orbit

open Space

variable {k : Type} [Field k] {B : Space k} {G : GD B}

section

variable {E Y : Space k} {H : GD Y} {π : E ⟶ B} (P : G.Action π)

/-- Map to an action groupoid. -/
def enter {f : Y ⟶ B} (F : H.Map G f) (g : Y ⟶ E) (o : g ≫ π = f)
    (eqv : ∀ {A} (a : H.arr A) h,
      P.act (F.arr.app a) (g.app (H.src.app a)) h = g.app (H.tgt.app a)) :
    H.Map P.gd g where
  arr := pb.lift F.arr (H.src ≫ g) (by rw [Category.assoc, o, GD.Map.square_src])
  src _ := rfl
  tgt a := eqv a (by subst f; exact F.src a)
  comp _ _ _ := Subtype.ext (Prod.ext (F.comp ..) (congrArg g.app (H.src_comp ..)))

lemma action_tgt {f : Y ⟶ E} (F : H.Map P.gd f) {A} (a : H.arr A) (b) (h)
    (eb : (F.arr.app a).val.1 = b) :
    P.act b (f.app (H.src.app a)) h = f.app (H.tgt.app a) :=
  Eq.trans (P.act_congr eb.symm (F.src a).symm) (F.tgt a)

end

structure Probe (G : GD B) where
  space : Space k
  base : space ⟶ B
  action : G.Action base

namespace Probe

variable (P : Probe G) {S T X Y Z : Nest G}

abbrev self : Nest G := ⟨_, P.action.gd, P.base, P.action.map⟩

/-- Product with the probe. -/
abbrev on (X : Nest G) : Nest G :=
  ⟨_, (P.action.pull X.root).gd, _, (P.action.pull X.root).map.trans X.root⟩

def proj (X : Nest G) : P.on X ⟶ X :=
  ⟨_, (P.action.pull X.root).map, rfl, rfl⟩

lemma cart (X : Nest G) : (P.proj X).map.Cart := GD.Action.cart _

def see (X : Nest G) : P.on X ⟶ P.self :=
  ⟨_, (P.action.equivariant_pull X.root).map, pb.condition .., rfl⟩

lemma square (X : Nest G) :
    IsPullback (P.see X).obj (P.proj X).obj P.base X.base :=
  pb.isPullback ..

lemma ext {f g : Y ⟶ P.on X} (e : f ≫ P.see X = g ≫ P.see X)
    (o : f ≫ P.proj X = g ≫ P.proj X) : f = g :=
  Nest.ext_of_cart (P.cart X) ((P.square X).hom_ext
    (congrArg Nest.Hom.obj e) (congrArg Nest.Hom.obj o)) o

lemma self_ext {f g : X ⟶ P.self} (e : f.obj = g.obj) : f = g :=
  Nest.ext e (P.action.cart.sq.hom_ext (f.arrs.trans g.arrs.symm)
    (by rw [GD.Map.square_src, GD.Map.square_src, e]))

def pair (a : Y ⟶ P.self) (b : Y ⟶ X) : Y ⟶ P.on X :=
  let g := pb.lift a.obj b.obj (a.objs.trans b.objs.symm)
  ⟨g, enter _ b.map g rfl (by
    intro A w _
    exact Subtype.ext (Prod.ext
      (action_tgt P.action a.map w _ _
        (congrArg (fun f => f.app w) (a.arrs.trans b.arrs.symm))) (b.map.tgt w))),
    b.objs, b.arrs⟩

@[reassoc (attr := simp)] lemma pair_see (a : Y ⟶ P.self) (b : Y ⟶ X) :
    P.pair a b ≫ P.see X = a := P.self_ext rfl

@[reassoc (attr := simp)] lemma pair_proj (a : Y ⟶ P.self) (b : Y ⟶ X) :
    P.pair a b ≫ P.proj X = b := rfl

def map (f : X ⟶ Y) : P.on X ⟶ P.on Y :=
  P.pair (P.see X) (P.proj X ≫ f)

@[reassoc (attr := simp)] lemma map_proj (f : X ⟶ Y) :
    P.map f ≫ P.proj Y = P.proj X ≫ f := rfl

@[reassoc (attr := simp)] lemma map_see (f : X ⟶ Y) :
    P.map f ≫ P.see Y = P.see X := P.pair_see ..

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.map (f ≫ g) = P.map f ≫ P.map g :=
  P.ext (by simp) rfl

lemma pb_proj (f : X ⟶ Y) :
    IsPullback (P.map f).obj (P.proj X).obj (P.proj Y).obj f.obj := by
  apply IsPullback.of_right _ (congrArg Nest.Hom.obj (P.map_proj f)) (P.square Y)
  rw [← Nest.comp_obj, map_see, f.objs]
  exact P.square X

lemma map_cart {f : X ⟶ Y} (h : f.map.Cart) :
    (P.map f).map.Cart :=
  by exact GD.Map.Cart.of_trans (D := (P.proj Y).map) ((P.cart X).trans h) (P.cart Y)

lemma map_pb {f : S ⟶ X} {g : S ⟶ Y} {h : X ⟶ T} {i : Y ⟶ T}
    (e : f ≫ h = g ≫ i) (sq : IsPullback f.obj g.obj h.obj i.obj) :
    IsPullback (P.map f).obj (P.map g).obj (P.map h).obj (P.map i).obj := by
  apply IsPullback.of_bot _ _ (P.pb_proj i)
  · rw [← Nest.comp_obj, ← Nest.comp_obj, map_proj, map_proj]
    exact (P.pb_proj f).paste_vert sq
  · rw [← Nest.comp_obj, ← Nest.comp_obj, ← map_comp, ← map_comp, e]

abbrev first (X : Nest G) := P.proj (P.on X)
abbrev second (X : Nest G) := P.map (P.proj X)

lemma face (X : Nest G) : P.first X ≫ P.proj X = P.second X ≫ P.proj X := rfl

lemma square_faces (X : Nest G) :
    IsPullback (P.first X).obj (P.second X).obj (P.proj X).obj (P.proj X).obj :=
  (P.pb_proj _).flip

lemma map_second (f : X ⟶ Y) :
    P.map (P.map f) ≫ P.second Y = P.second X ≫ P.map f := by
  rw [second, second, ← map_comp, ← map_comp, map_proj]

end Probe
end Orbit
end OAI.NumberTheory.Langlands.AG
