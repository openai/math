module

public import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-!
# Vertical composition of natural transformations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace GD

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}

lemma compose_squares {A : CommAlgCat.{0} k} {a b c u v w x : H.arr A}
    {h₁ h₂ h₃ h₄ h i j l}
    (s : H.comp u b h₁ = H.comp a w h₂)
    (t : H.comp v c h₃ = H.comp b x h₄) :
    H.comp (H.comp u v h) c i = H.comp a (H.comp w x j) l := by
  rw [H.assoc]
  refine (H.comp_congr (h' := by rw [H.src_comp]; exact h₁) rfl t).trans ?_
  refine (H.assoc u b x h₁ (by rw [H.tgt_comp]; exact h₄)).symm.trans ?_
  exact (H.comp_congr (h' := by rw [H.tgt_comp]; exact j) s rfl).trans (H.assoc ..)

def Transform.vertical {f g h : X ⟶ Y} {a : Map G H f} {b : Map G H g} {c : Map G H h}
    (u : Transform a b) (v : Transform b c) : Transform a c where
  obj := {
    app x := H.comp (u.obj.app x) (v.obj.app x) ((u.edge x).link (v.edge x))
    naturality φ x := (H.comp_congr (u.obj.naturality φ x)
      (v.obj.naturality φ x)).trans (H.map_comp ..).symm
  }
  edge x := (u.edge x).comp (v.edge x)
  natural d := compose_squares (u.natural d) (v.natural d)

end GD
end OAI.NumberTheory.Langlands.AG

