module

public import OAI.NumberTheory.Langlands.AG.Bend.Virtual
public import OAI.NumberTheory.Langlands.AG.Bend.Twin
public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.CanNet
public import OAI.NumberTheory.Langlands.AG.TotalAffine
public import OAI.NumberTheory.Langlands.AG.Separated
public import OAI.NumberTheory.Langlands.AG.Locally

/-!
# Atlas on the deformation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

lemma canNet {f : Y ⟶ X} {m : H.Map G f} (h : G.CanNet)
    (c : m.Cart) (a : Affine f) : H.CanNet where
  src := h.src.base c.sq
  atlas := by
    obtain ⟨R, x, b, d⟩ := h.atlas
    obtain ⟨R', _, i, sq⟩ := a.exists_sq (ofPoint x)
    refine ⟨R', i.app (𝟙 _), ?_⟩
    rw [ofPoint_app_id]
    exact ⟨b.base sq.flip, d.base sq.flip⟩

lemma b_affine : Affine (b X) := (QC.unit_isLine X).isBundle.affine

lemma root_affine (z : QIdeal.Stamp X) : Affine (root z) := by
  have hd : Affine (dir z) := z.L.dual.isLine.isBundle.affine
  have hs : Affine (sectionMap z) := Affine.of_comp (Affine.of_isIso (𝟙 _)) hd.separated
  exact ((hs.base (square z)).comp (hd.base (cylinder z))).comp b_affine

lemma pole_can (h : G.CanNet) : (GDV s).CanNet :=
  canNet h (action s).cart (root_affine _)

lemma initial_can (h : G.CanNet) : (GDW s).CanNet := by
  have a : Affine (atZero X) := Affine.of_comp (Affine.of_isIso (𝟙 _)) b_affine.separated
  apply canNet (m := atStart s) (pole_can s h) _ (a.base (fiber_zero _).flip)
  apply GD.restrict_cart_of_point
  intro A e v hv
  exact ⟨⟨_, (edge_t s ⟨hv, rfl⟩).symm.trans v.property⟩, rfl⟩

end Bend
end OAI.NumberTheory.Langlands.AG
