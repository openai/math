module

public import OAI.NumberTheory.Langlands.DG.Ran.RangeIntro
public import OAI.NumberTheory.Langlands.DG.Component

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Ran

open DGCat CategoryTheory

variable {C : DGCat.{0}} {D : DGCat} {K : Shape} {p : ℤ → Prop}

variable {A : DGCat.{0}} (F : Enh C A) {J : Strict A D} (j : J.QFF)
include j

theorem sub (x y) :
    ((J.post C.bar).obj F).FFIn x y p ↔ F.FFIn x y p := by
  apply forall₂_congr
  intro n _
  change Function.Bijective (fun f : C.Ext x y n => ((J.post _).obj F).extMap f) ↔ _
  simp_rw [Obj.post_extMap]
  have b : Function.Bijective (fun f : A.Ext (F.ob x) (F.ob y) n => J.extMap f) := j _ _ _
  exact b.of_comp_iff' (fun f => F.extMap f)

theorem post_sub (x y) :
    (((J.post C.bar).obj F).post K).FFIn x y p ↔ (F.post K).FFIn x y p := by
  rw [← J.enh_comp,Obj.comp_post,J.enh_post,Strict.enh_comp]
  exact sub _ (Cell.qff_post j K) x y

theorem reflect (h : Good ((J.post C.bar).obj F)) : Good F where
  post r _ _ w := (post_sub F j _ _).mp
    (h.post r (fun _ _ => (sub F j _ _).mpr (w _ _)))
  lift {L} _ r z X w g e := by
    obtain ⟨x,α,rfl,hα⟩ := h.lift (X := X) r z (fun _ _ => (sub F j _ _).mpr (w _ _))
      ((J.post L).obj g) (fun i => J.h.mapIso (e i))
    obtain ⟨β,hβ⟩ := rebase (J.post_comp F x) α
    have t := Cell.qff_post j L
    have := t.full
    have := t.faithful
    have := j.faithful
    refine ⟨x,(J.post L).h.preimageIso β,rfl, fun i => heq_of_eq (J.h.map_injective ?_)⟩

    rw [← atV_post,Functor.preimageIso_hom,Functor.map_preimage]
    exact eq_of_heq ((hβ i).trans (hα i))



theorem preserve (h : Good F) : Good ((J.post C.bar).obj F) where
  post r _ _ w := (post_sub F j _ _).mpr
    (h.post r (fun _ _ => (sub F j _ _).mp (w _ _)))
  lift {L} _ r z X w g e := by
    obtain ⟨f,a,_,_⟩ := Cell.qff_lift j g (fun i => F.ob (X i)) e
    have := j.faithful
    have := j.full
    obtain ⟨x,α,rfl,hα⟩ := h.lift (X := X) r z (fun _ _ => (sub F j _ _).mp (w _ _)) f
      (fun i => J.h.preimageIso (e i ≪≫ (isoV a i).symm))
    obtain ⟨β,hβ⟩ := rebase (J.post_comp F x).symm ((J.post L).h.mapIso α ≪≫ a)
    refine ⟨x,β,rfl,fun i => (hβ i).trans (heq_of_eq ?_)⟩
    rw [Iso.trans_hom,atV_comp,Functor.mapIso_hom,atV_post,eq_of_heq (hα i),
      Functor.preimageIso_hom,Functor.map_preimage,Iso.trans_hom,Iso.symm_hom,isoV_inv,
      Category.assoc,atV_inv_hom_id,Category.comp_id]

end Ran
end OAI.NumberTheory.Langlands.DG
