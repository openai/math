module

public import OAI.NumberTheory.Langlands.AG.Groupoid
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.Fpqc
import OAI.NumberTheory.Langlands.AG.BComplex.BaseChange

/-! # Descent property for WK -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space BComplex

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f f' : X ⟶ Y} {a : G.Map H f} {b : G.Map H f'}

namespace WPerf

lemma step_congr (P : WPerf X G.steps) {A B} {φ ψ : A ⟶ B} {x y}
    (c : G.Step φ x y) (d : G.Step ψ x y)
    (e : φ = ψ) (h : c.val = d.val) (v) : (P.map c).m v = (P.map d).m v := by
  subst ψ; cases GD.Step.ext h; rfl

lemma iso_transform (P : WPerf Y H.steps) (t : GD.Transform a b) :
    Iso (P.pullF a.steps) (P.pullF b.steps) := by
  refine ⟨⟨fun x => P.map (t.edge x).step,?_⟩,fun x => (P.cart (t.edge x).step).eqv⟩
  intro A B φ x y c
  change G.Step φ x y at c
  refine (P.comp (t.edge x).step (c.push b)).trans
    (Rel.trans ?_ (P.comp (c.push a) (t.edge y).step).symm)
  apply rel_ext
  refine P.step_congr _ _ ((Category.id_comp φ).trans (Category.comp_id φ).symm) ?_
  change H.comp (H.arr.map φ (t.obj.app x)) (b.arr.app c.val) _ =
    H.comp (H.arr.map (𝟙 B) (a.arr.app c.val)) (t.obj.app y) _
  simpa only [← t.obj.naturality,Space.map_id,c.edge.src,c.edge.tgt] using t.natural c.val

end WPerf

namespace WK

lemma pullG_eq {s : Set X.Pt} {u : Set Y.Pt} (t : GD.Transform a b)
    (h : ptMap f ⁻¹' u ⊆ s) (h' : ptMap f' ⁻¹' u ⊆ s) :
    pullG a h = pullG b h' := by
  apply WK.ext; intro P hp
  rw [pullG_of,pullG_of]
  exact of_iso (P.iso_transform t) _ _

variable (k) in
class StackAPI : Prop where
  restrict {X Y : Space k} (H : GD Y) {f : X ⟶ Y} (hf : FpqcSurj f)
    {s : Set X.Pt} {t : Set Y.Pt} (h : ptMap f ⁻¹' t = s) :
    Function.Bijective (pullG (H.restrictMap f) h.subset)

end WK
end OAI.NumberTheory.Langlands.AG
