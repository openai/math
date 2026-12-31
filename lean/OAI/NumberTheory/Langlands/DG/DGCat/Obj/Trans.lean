module

public import OAI.NumberTheory.Langlands.DG.DGCat.Obj.Enh
public import OAI.NumberTheory.Langlands.DG.AtV

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace DGCat.Obj

open CategoryTheory Diag Shape

variable {C : DGCat.{0}} {D : DGCat} {F G : Enh C D}

theorem homotopic_first_nat (a : (C ⇉ D).Z F G) {X Y} {f : C.hom X Y}
    {n} (hf : Deg n f) (df : (C.hom _ _).d f = 0) :
    Homotopic (D.comp (G.first f) ((vert D X).map a.1))
      (D.comp ((vert D Y).map a.1) (F.first f)) := by
  have e := eval_d (show Deg 0 a.1 from a.2.1) (C.single f)
  rw [a.2.2,C.d_single,df,(C.prim_single f).delta,map_add,map_add,
    cross_join,cross_join,cross_join,cross_join,
    Gr.signs_apply _ (C.bar.deg_point _),Gr.signs_apply _ (C.deg_single hf),
    Gr.signs_apply _ (C.bar.deg_point _),Gr.signs_apply _ (C.deg_single hf)] at e
  simp [F.point,G.point] at e
  refine ⟨- eval a.1 (C.single f), ?_⟩
  rw [map_neg]
  symm
  apply eq_neg_of_add_eq_zero_right
  rw [← add_sub_assoc]
  exact e.symm

theorem shift_trans' [Stable C] [Stable D] (η : F ⟶ G) (n) (X) :
    atV η ((C.shiftF n).obj X) ≫ G.liftChain.cmp n X =
      F.liftChain.cmp n X ≫ (D.shiftF n).h.map (atV η X) := by
  obtain ⟨a,rfl⟩ := (C ⇉ D).π_surjective η
  rw [atV_π,atV_π,ChainLift.cmp,ChainLift.cmp,Strict.h_map_π,
    ← D.π_zcomp,← D.π_zcomp,D.π_eq_homotopic]
  dsimp only [zcomp,ChainLift.cmpZ]
  rw [shiftF_zmap,D.assoc,D.assoc,D.assoc,
    ← D.assoc (D.shift (F.h.obj X) n).from_,Shift.left_inv,D.id_comp]
  exact (homotopic_first_nat a (C.shift X n).from_deg (C.shift X n).d_from).post
    (Shift.to_deg _) (Shift.d_to _)

end DGCat.Obj
end OAI.NumberTheory.Langlands.DG
