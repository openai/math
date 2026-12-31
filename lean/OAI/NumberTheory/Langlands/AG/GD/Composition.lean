module

public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-! # Composition lemmas in a groupoid -/

@[expose] public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k]
variable {X Y : Space k} {A : CommAlgCat.{0} k}
variable (G : GD X)

lemma comp_congr {a b c d : G.arr A} {h h'} (e : a = c) (e' : b = d) :
    G.comp a b h = G.comp c d h' := by
  cases e; cases e'; rfl

lemma comp_inv_cancel (a b : G.arr A) (h i) :
    G.comp (G.comp a b h) (G.inv.app b) i = a := by
  refine (G.assoc ..).trans ?_
  exact (G.comp_congr (h' := by simp [h]) rfl (G.comp_inv ..)).trans (G.comp_id ..)

lemma cancel_right {a b c : G.arr A} {h i} (e : G.comp a c h = G.comp b c i) :
    a = b :=
  (G.comp_inv_cancel _ _ h (by simp)).symm.trans <|
    (G.comp_congr e rfl).trans (G.comp_inv_cancel _ _ i (by simp))

lemma id_of_idempotent {a : G.arr A} {h} (e : G.comp a a h = a) :
    a = G.id.app (G.src.app a) :=
  G.cancel_right (e.trans (G.id_comp _ _ (by simp)).symm)

variable {G} {H : GD Y} {f : X ⟶ Y}

@[simp] lemma Map.map_id (F : Map G H f) (x : X A) :
    F.arr.app (G.id.app x) = H.id.app (f.app x) := by
  simpa using H.id_of_idempotent <| (F.comp _ _ (by simp)).symm.trans
    (congrArg _ (G.id_comp x (G.id.app x) _))

end OAI.NumberTheory.Langlands.AG.GD
