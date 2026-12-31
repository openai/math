module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCheck
public import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QDim

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.FiniteType

/-!
# Duality at the point
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

lemma fibers_pt [QP X] (d : ℕ) : FibersPureDim (toPt X) d ↔ PureDim X d :=
  fibersPureDim_toPt_iff (FTSep.finiteType X).locallyFiniteType.locallyFiniteExpansion d

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]
variable [Refinement k] [GBasic k] [QOps k] [SoberAPI k]

lemma qFlat_pt [QP X] {d} (h : PureDim X d) :
    (qFlat (toPt X) d).eval (ptClass k) = topClass X d := by
  rw [← top_pt, qFlat_top _ (flat_base X) ((fibers_pt _).mpr h)
    (fun x => (iDim_pt x).le),zero_add]

variable [RedAPI k] [GPushAPI k] [GLengthAPI k]

lemma point_surj_qp [QP X] (z : CH X) : ∃ α : Op (toPt X), α.eval (ptClass k) = z := by
  change z ∈ (Op.onClass (ptClass k) (toPt X)).range
  induction z using ch_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | smul _ _ h => exact Submodule.smul_mem _ _ h
  | cl x =>
    obtain ⟨T,_,f,hf,w,e⟩ := from_whole x
    obtain ⟨n,hn,h⟩ := w.pure
    refine ⟨(qFlat (toPt T) n).post f (Subsingleton.elim ..),?_⟩
    change ((qFlat _ _).post _ _).eval _ = _
    rw [Op.post_eval _ hf.bproper (BMLaws.rep_good _),qFlat_pt h,hn,e]

lemma point_surj [Good X] (f : X ⟶ pt k) (z : CH X) :
    ∃ α : Op f, α.eval (ptClass k) = z := by
  obtain ⟨Y,_,m,hm⟩ := good_model (ringChar k) X
  have h := bequiv_of_model hm
  obtain ⟨w,rfl⟩ := (h.bijective (.id_horiz m)).surjective z
  have g := ChowModelAPI.proj_equiv (ringChar k) Y
  obtain ⟨α,hα⟩ := point_surj_qp (push (perfection.proj _ Y) w)
  refine ⟨(α.thenAs g.op rfl).post m (Subsingleton.elim ..),?_⟩
  rw [Op.post_eval _ h.proper (BMLaws.rep_good _),
      Op.thenAs_eval _ _ _ g.proper.rep,hα]
  exact congrArg _ (g.op_push (.id_horiz _) w)

theorem chowPoint [HomogeneousSeeds (Space k)] : ChowPointAPI k := by
  refine ⟨ptClass_grade k,point_surj,?_⟩
  intro Y _ f j y hy
  obtain ⟨α,h⟩ := point_surj f y
  refine ⟨α.part _, ?_, α.part_degree (BMLaws.rep_good _) _⟩
  unfold Op.eval at *
  rw [Op.part_action _ (BMLaws.rep_good _) _ _ (ptClass_grade k), h,
    show 0 - (0 - j) = j by omega, (CycleAPI.split _).proj_self hy]

end ChowBuild
end OAI.NumberTheory.Langlands.AG
