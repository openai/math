module

public import OAI.NumberTheory.Langlands.DG.Ran.RangeIntro

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Ran

open DGCat CategoryTheory

variable {C : DGCat.{0}} {D : DGCat} {K : Shape} {p : ℤ → Prop}

variable {F G : Enh C D}

private theorem pre {x y z : D.Obj} (e : x ≅ y) (n) :
    Function.Bijective (fun f : D.Ext y z n => f.pre e.hom) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f => f.pre e.inv, fun _ => ?_, fun _ => ?_⟩
  · beta_reduce
    rw [← Ext.pre_comp,e.inv_hom_id,Ext.pre_id]
  · beta_reduce
    rw [← Ext.pre_comp,e.hom_inv_id,Ext.pre_id]

private theorem post {x y z : D.Obj} (e : x ≅ y) (n) :
    Function.Bijective (fun f : D.Ext z x n => f.post e.hom) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨fun f => f.post e.inv, fun _ => ?_, fun _ => ?_⟩
  · beta_reduce
    rw [← Ext.post_comp,e.hom_inv_id,Ext.post_id]
  · beta_reduce
    rw [← Ext.post_comp,e.inv_hom_id,Ext.post_id]

theorem via (e : F ≅ G) {x y} (h : F.FFIn x y p) : G.FFIn x y p := by
  intro n hn
  change Function.Bijective (fun f : C.Ext x y n => G.extMap f)
  rw [← (pre (isoV e x) n (z := G.ob y)).of_comp_iff']
  rw [Function.comp_def,isoV_hom]
  simp_rw [← Obj.nat_ext]
  exact (post (isoV e y) n).comp (f := fun f : C.Ext x y n => F.extMap f) (h n hn)

theorem iso (e : F ≅ G) (h : Good F) : Good G where
  post {K} _ r _ _ w :=
    via ((postFunctor K C D).h.mapIso e)
      (h.post r (fun i j => via e.symm (w i j)))
  lift r z X w g b := by
    obtain ⟨x,α,rfl,hα⟩ := h.lift r z (fun i j => via e.symm (w i j)) g
      (fun i => isoV e (X i) ≪≫ b i)
    refine ⟨x,(x.pre D).h.mapIso e.symm ≪≫ α,rfl,fun i => heq_of_eq ?_⟩
    change atV ((x.pre D).h.map e.inv ≫ α.hom) i = _
    rw [atV_comp, atV_pre, eq_of_heq (hα i), Iso.trans_hom, isoV_hom, atV_inv_hom_id_assoc]

end Ran
end OAI.NumberTheory.Langlands.DG
