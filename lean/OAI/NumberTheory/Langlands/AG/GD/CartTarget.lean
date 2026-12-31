module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Cartesianity at the target
-/

public section

namespace OAI.NumberTheory.Langlands.AG.GD

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k]
variable {X Y : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}
variable {A : CommAlgCat.{0} k}

lemma twiceInv (a : G.arr A) : G.inv.app (G.inv.app a) = a :=
  G.cancel_right (c := G.inv.app a) (h := by simp) (i := by simp) (by simp)

lemma Map.flipInv (F : Map G H f) (a : G.arr A) :
    F.arr.app (G.inv.app a) = H.inv.app (F.arr.app a) :=
  H.cancel_right (i := by simp) ((F.comp _ a (by simp)).symm.trans <| by simp)

lemma Map.Cart.tgtCart {F : Map G H f} (c : F.Cart) :
    IsPullback F.arr G.tgt H.tgt f := by
  refine isPullback_of_app (by ext; simp) ?_ ?_
  · intro A a b hf hg
    have : G.inv.app a = G.inv.app b := c.sq.app_ext
      (by rw [F.flipInv, hf, F.flipInv]) (by simpa)
    rw [← twiceInv a, this, twiceInv]
  · intro A a x e
    obtain ⟨b, hb, hb'⟩ := c.sq.exists_app (H.inv.app a) x (by simpa)
    exact ⟨G.inv.app b, by rw [F.flipInv, hb, twiceInv], by simpa⟩

end OAI.NumberTheory.Langlands.AG.GD
