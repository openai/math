module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Walk
public import OAI.NumberTheory.Langlands.DG.Graph.QuiverBox

/-! # Apply a walk uniformly in a second graph coordinate -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart

open DG CategoryTheory

variable {G H K L M N : Graph} {C : Type} [SmallCategory C]

namespace Walk

@[instance_reducible]
def box (w : Walk G H) (g : L.Map M) : Walk (G.box L) (H.box M) where
  obj p := (w.obj p.1, g.obj p.2)
  path
    | .horizontal e a => (w.path e).map (H.row M (g.obj a))
    | .vertical x f => .edge (.vertical (w.obj x) (g.map f))

lemma box_strict (u : G.Map H) (g : L.Map M) :
    (strict u).box g = strict (u.box g) := by
  unfold box strict
  congr 1
  funext _ _ e
  cases e <;> rfl

lemma box_pre (w : Walk G H) (g : L.Map M) (v : K.Map G) (h : N.Map L) :
    (w.box g).pre (v.box h) = (w.pre v).box (h.comp g) := by
  unfold pre box
  congr 1
  funext _ _ e
  cases e <;> rfl

private lemma row_naturality {x y} (t : Trail H x y)
    (a) (u : H.Map K) (h : M.Map N) :
    (t.map (H.row M a)).map (u.box h) = (t.map u).map (K.row N (h.obj a)) := by
  cases t <;> rfl

lemma box_post (w : Walk G H) (g : L.Map M) (u : H.Map K) (h : M.Map N) :
    (w.box g).post (u.box h) = (w.post u).box (g.comp h) := by
  unfold post box
  congr 1
  funext _ _ e
  cases e with
  | horizontal e a => exact row_naturality (w.path e) (g.obj a) u h
  | vertical => rfl

lemma follows_post {X : G.Rep C} {Z : K.Rep C} {w : Walk G H} {u : H.Map K} :
    (w.post u).Follows X Z ↔ w.Follows X (Z.pre u) := by
  refine ⟨?_, Follows.push⟩
  rintro ⟨r⟩
  exact ⟨⟨r.iso, fun e => Trail.costs_map.mp (r.costs e)⟩⟩

private lemma trail_id {x y} (t : Trail H x y) : t.map (.id _) = t := by cases t <;> rfl

lemma post_id (w : Walk G H) : w.post (.id _) = w := by
  cases w
  unfold post
  congr 1
  funext _ _ e
  exact trail_id _

variable {w : Walk G H} {g : L.Map M} {X : (G.box L).Rep C} {Y : (H.box M).Rep C}

lemma backward {x y} (t : Trail H x y) (g : L.Map M) (a) {f} :
    (t.map (H.row M (g.obj a))).Costs Y f →
    (t.map (H.row L a)).Costs (Y.pre ((Graph.Map.id _).box g)) f := by
  cases t <;> exact id

lemma Follows.vertical (h : (w.box g).Follows X Y) :
    (w.box (.id _)).Follows X (Y.pre ((Graph.Map.id _).box g)) := by
  rw [← follows_post, box_post, post_id]
  exact h

/-- If both boxes use the same second graph, reindex it. -/
@[instance_reducible]
def Ride.twist {Y : (H.box L).Rep C} (h : (w.box (.id _)).Ride X Y) (a : N.Map L) :
    (w.box (.id _)).Ride
      (X.pre ((Graph.Map.id _).box a))
      (Y.pre ((Graph.Map.id _).box a)) where
  iso p := h.iso (p.1, a.obj p.2)
  costs e := by
    cases e with
    | horizontal e b => exact backward (w.path e) a b (h.costs (.horizontal e (a.obj b)))
    | vertical x f => exact h.costs (.vertical x (a.map f))

lemma Ride.vertical_inv (r : (w.box g).Ride X Y) (x : G.Obj) {a b} (e : L.edge a b) :
    Y.map (.vertical (w.obj x) (g.map e)) ≫ (r.iso (x,b)).inv =
      (r.iso (x,a)).inv ≫ X.map (.vertical x e) := by
  rw [← cancel_mono (r.iso (x,b)).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc]
  exact Eq.symm (r.costs (.vertical x e))

end Walk
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
