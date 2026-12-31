module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-! Testing a morphism property on slices of a groupoid action. -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open Space

variable {k : Type} [CommRing k] {X Y S T : Space k} {f : X ⟶ Y} {g : Y ⟶ S}
    {G : GD S} {P : G.Action (f ≫ g)} {Q : G.Action g}

private lemma act_inv {A} {a : G.arr A} {y : Y A} {h h'} :
    Q.act a (Q.act (G.inv.app a) y h) h' = y := by
  rw [← Q.act_comp _ _ _ (by simp) h]; simp

variable (h : P.Equivariant Q (refl G) f)
include h

lemma Equivariant.switch (b : T ⟶ Q.gd.arr) :
    ∃ i, IsPullback i (pb.snd f (b ≫ Q.gd.src)) f (b ≫ Q.gd.tgt) := by
  let a := b ≫ Q.map.arr
  let y := b ≫ Q.gd.src
  have ae {A} (t : T A) : G.src.app (a.app t) = g.app (y.app t) := (b.app t).property
  let i : pb f y ⟶ X :=
    { app z := P.act (a.app z.val.2) z.val.1 (by rw [ae,comp_app f g,z.property])
      naturality φ z := (P.act_congr (a.naturality φ _) rfl).trans (P.act_map _ _ _ _) }
  refine ⟨i,isPullback_of_app (hom_ext fun _ z =>
    (h.act ..).trans (Q.act_congr rfl z.property)) ?_ ?_⟩

  · rintro A ⟨⟨x,t⟩,_⟩ ⟨⟨x',t'⟩,_⟩ e eqt
    change t = t' at eqt
    subst t'
    change P.act _ x _ = P.act _ x' _ at e
    refine Subtype.ext (Prod.ext ?_ rfl)
    exact (P.inv_act (h' := by simp only [src_inv, app_act])).symm.trans
      ((P.act_congr rfl e (h' := by simp only [src_inv, app_act])).trans P.inv_act)
  · intro A x t e
    change f.app x = Q.act (a.app t) (y.app t) (ae t) at e
    refine ⟨⟨(P.act (G.inv.app (a.app t)) x (by rw [src_inv,comp_app f g,e,Q.app_act]),t),
      (h.act ..).trans ((Q.act_congr rfl e (h' := by simp)).trans Q.inv_act)⟩,act_inv,rfl⟩

lemma Equivariant.prop (R : MorProp k) [BaseStable R] [TargetLocal R]
    (hs : ZarSurj (prod.lift G.src G.tgt)) (hz : RelZariski f) (s : pt k ⟶ S)
    (w : R (pb.snd f (pb.fst g s))) : R f := by
  refine TargetLocal.mk_local hz fun {A} y => (hs (g.app y,s.app ())).mono ?_
  rintro B φ ⟨a,e⟩
  have he : G.src.app a = g.app (Y.map φ y) :=
    (congrArg Prod.fst e).trans (g.naturality ..).symm
  let b := ofPoint (show Q.gd.arr B from ⟨(a,_),he⟩)
  obtain ⟨i,sq⟩ := h.switch b
  have ht : g.app (Q.act _ _ he) = s.app () :=
    (Q.app_act ..).trans ((congrArg Prod.snd e).trans (s.naturality ..).symm)
  rw [show ofPoint (Y.map φ y) = b ≫ Q.gd.src from show _ from (by unfold b; rw [ofPoint_comp]; rfl)]
  exact BaseStable.factor R (pb.isPullback ..) w sq (ofPoint ⟨(_,()),ht⟩)
    (by unfold b; erw [ofPoint_comp,ofPoint_comp]; rfl)

end OAI.NumberTheory.Langlands.AG.GD.Action
