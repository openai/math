module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.RFlat
public import OAI.NumberTheory.Langlands.AG.QPCycle
public import OAI.NumberTheory.Langlands.AG.ChowBuild.QCheck

public import OAI.NumberTheory.Langlands.AG.LengthPush

import OAI.NumberTheory.Langlands.StalkSmooth
import OAI.NumberTheory.Langlands.AG.Reduced
import OAI.NumberTheory.Langlands.AG.ChowBuild.PointRR

/-!
# Cycles and flat pull on ordinary schemes
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Langlands

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable {i : ℤ} {d : ℕ}

lemma unit_cycle_reduced [FTSep X] [GLengthAPI k] (h : Reduced X)
    (b : Bounded X i) (x : X.Pt) (hx : iDim x = i) :
    (QC.unit X).cycle i x = 1 := by
  have := h.stalk x
  have := GLengthAPI.t0 X
  have hs (p) : ptMap (ofStalk x) p = x := by
    by_contra he
    exact (iDim_lt (GLengthAPI.dim_finite X) ((ptMap_ofStalk_le x p).lt_of_ne he)).not_ge
      ((b _).trans_eq hx.symm)
  have hf : IsField (stalk x) := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
    ⟨fun _ _ => (ptSpec _).symm.injective
      ((ofStalk_embedding x).injective ((hs _).trans (hs _).symm))⟩
  rw [b.unit.cycle_apply hx,QC.qLength,QC.stalkLength]
  change ((Module.length (stalk x) (stalk x)).toNat : ℚ) = 1
  rw [Module.length_eq_one_iff.mpr ?_]
  · simp
  let := hf.toField
  infer_instance


variable [QP X] [QP Y] {f : Y ⟶ X}

lemma redPt_whole [RedAPI k] (x : X.Pt) :
    ∃ (t : (redPt x).space.Pt), ptMap (redPt x).ι t = x ∧
      Whole (redPt x).space (iDim x) := by
  let f := (redPt x).ι
  have hf : ClosedImm f := RedAPI.closed isClosed_closure
  have e : Set.range (ptMap f) = closure {x} := range_red _
  obtain ⟨y,hy⟩ := e.symm.subset (subset_closure (Set.mem_singleton x))
  have dy : iDim y = iDim x := by
    rw [← iDim_eq_of_dimCl (dimCl_of_closedEmbedding hf.pt y),hy]
  exact ⟨y,hy,reduced_red _,y,dy,fun z => hf.pt.isInducing.specializes_iff.mp (by
    rw [hy, specializes_iff_mem_closure]
    exact e.subset ⟨z,rfl⟩)⟩

variable [SoberAPI k]

lemma Bounded.base (h : Bounded X i) (hd : FibersPureDim f d) :
    Bounded Y (i + d) := fun _ => hd.dim i (h _)

lemma exists_pt_qp [ChowField k] [Refinement k] [RedAPI k] [GLengthAPI k]
    (hf : Flat f) (hd : FibersPureDim f d)
    (x : X.Pt) (y : Y.Pt) (e : x ≤ ptMap f y) :
    ∃ v ≤ y, ptMap f v = x ∧ iDim v = iDim x + d := by
  let T := (redPt x).space
  let a := (redPt x).ι
  have : QP T := RedAPI.qp isClosed_closure
  have ha : ClosedImm a := RedAPI.closed isClosed_closure
  have r : Set.range (ptMap a) = closure {x} := range_red _
  obtain ⟨_,_,w⟩ := redPt_whole x
  obtain ⟨n,in',hn⟩ := w.pure
  obtain ⟨U,b,g,sq⟩ := obtain_pb f a
  have := Refinement.pullback sq
  obtain ⟨yu,rfl⟩ := (sq.range_ptMap.trans (congrArg _ r)).symm.subset (pt_le_iff.mp e)
  have := SoberAPI.sober U
  obtain ⟨v,min,le⟩ := pt_exists_isMin yu
  have dv : iDim v = iDim x + d := by
    rw [← in',iDim,qpure (hf.base sq) (hd.base sq) hn _ min,ENat.toNat_natCast]
    simp [add_comm]
  have ev : iDim (ptMap b v) = iDim x + d :=
    (iDim_eq_of_dimCl (dimCl_of_closedEmbedding (ha.base sq.flip).pt v)).trans dv
  refine ⟨_,ptMap_mono _ le,?_,ev⟩
  have := GLengthAPI.t0 X
  by_contra ne
  have l : x ≤ ptMap f (ptMap b v) := by
    rw [← ptMap_comp,sq.w,ptMap_comp,pt_le_iff]
    exact r.subset ⟨_,rfl⟩
  have := iDim_lt (GLengthAPI.dim_finite X) (l.lt_of_ne (Ne.symm ne))
  have := hd.iDim_le (ptMap b v)
  omega

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]
variable [Orientation k] [FlatBasic k] [QPFlatAPI k]

lemma pull_push_cut (h : BFlat f d)
    [Good T] [Good U] {a : T ⟶ X} {b : U ⟶ Y} {g : U ⟶ T}
    (sq : IsPullback b g f a) (ha : BProper a) (z : Cy T) :
    Cy.pull f (Cy.push a z) = Cy.push b (Cy.pull g z) := by
  induction z using Cy.inductionOn with
  | gen x =>
    unfold Cy.pull
    rw [← flatOp_base h sq]
    apply Cy.cut_push sq ha h.degree (Cy.gen_mem_graded.mpr rfl)
      (isClosed_closure (s := {ptMap a x}))
      (Cy.gen_supported.mpr (subset_closure rfl))
    rw [sub_neg_eq_add]
    exact fun _ hy => h.fibers.dim _ (le_trans
      (dimLE_closurePt (CycleAPI.dim_finite X) _ hy)
      (CycleAPI.ptMap_le a x))
  | _ => simp [*]

omit [SoberAPI k] [Biv (Space k)] [Orientation k] [FlatBasic k] [QPFlatAPI k] in
lemma rawPush_eq (h : Proper f) : Cy.rawPush f = Cy.push f := by
  exact Cy.ext (fun _ => (Cy.rawPush_gen ..).trans (Cy.push_gen_qp h.bproper _).symm)

variable [TowerAPI k] [Refinement k] [QOps k] [MatchFlat k]
variable [GBasic k] [GLengthExact k]

lemma pull_unit (h : BFlat f d) (b : Bounded X i) :
    Cy.pull f ((QC.unit X).cycle i) = (QC.unit Y).cycle (i+d) := by
  have by' := b.base h.fibers
  unfold Cy.pull
  apply Cy.classMap_inj (fun y _ => by' y) _
    ((QC.unit Y).cycle_graded _)
  · have w : Quality false f d := ⟨h.flat,h.fibers,by simp⟩
    rw [Cy.classMap_cut,← G.proj_rr_cl b.unit,← G.proj_rr_cl by'.unit,
      MatchFlat.op,w.rflat]
    exact qFlat_top f h.flat h.fibers b
  · simpa using Cy.cut_graded h.degree ((QC.unit X).cycle_graded i)

lemma pull_point (h : BFlat f d) (x : X.Pt) [RedAPI k]
    [GPushAPI k] [GLengthPushAPI k] (le : iDim x ≤ i) :
    Cy.pull f (G.cycle X i (G.cl _ (pointSheaf x))) =
      G.cycle Y (i+d) (G.pull f _ (dimLE X i) (G.cl _ (pointSheaf x))) := by
  let T := (redPt x).space
  let a := (redPt x).ι
  have : QP T := RedAPI.qp isClosed_closure
  have ha : ClosedImm a := RedAPI.closed isClosed_closure
  have pa := ha.bproper.proper
  obtain ⟨_,_,w⟩ := redPt_whole x
  have ht : Bounded T i := fun t => (w.bound t).trans le
  obtain ⟨U,b,g,sq⟩ := obtain_pb f a
  have := Refinement.pullback sq
  have pb := pa.base sq.flip
  unfold pointSheaf
  rw [← G.push_affine pa ha.affine (mapsTo_dimLE _ _) ht.unit,
    G.pull_push sq.flip pa h.flat (mapsTo_dimLE _ _) (h.fibers.dim _)
      ((h.fibers.base sq).dim _) (mapsTo_dimLE _ _),
    G.cycle_push pa,G.cycle_push pb,rawPush_eq pa,rawPush_eq pb,
    pull_push_cut h sq pa.bproper,G.pull_cl (h.flat.base sq)
      ((h.fibers.base sq).dim _) ht.unit,G.cycle_cl ht.unit,
    pull_unit (h.base sq) ht]
  rw [← G.cycle_cl (ht.base (h.fibers.base sq)).unit]
  rfl

variable [RedAPI k] [GPushAPI k] [GLengthPushAPI k]

lemma pull_gc (h : BFlat f d) (z : G.filt X i) :
    Cy.pull f (G.cycle X i z) =
      G.cycle Y (i+d) (G.pull f _ _ z) := by
  induction z using G.induction_filt with
  | point x le => exact pull_point h x le
  | _ => simp [*]

lemma pull_qp (h : BFlat f d)
    {y : Y.Pt} {x : X.Pt} (e : ptMap f y = x)
    (hd : iDim y = iDim x + d) :
    0 < Cy.pull f (Cy.gen x) y ∧
    (Smooth f → Cy.pull f (Cy.gen x) y = 1) := by
  let T := (redPt x).space
  let a := (redPt x).ι
  have : QP T := RedAPI.qp isClosed_closure
  have ha : ClosedImm a := RedAPI.closed isClosed_closure
  have pa := ha.bproper.proper
  obtain ⟨t,et,w⟩ := redPt_whole x
  have ht := w.bound
  obtain ⟨U,b,g,sq⟩ := obtain_pb f a
  have := Refinement.pullback sq
  have hb := ha.base sq.flip
  have := hb.mono
  obtain ⟨v,rfl,-⟩ := sq.exists_pt y t (e.trans et.symm)
  have hx : Cy.gen x = Cy.push a ((QC.unit T).cycle (iDim x)) := by
    rw [← rawPush_eq pa,← G.cycle_cl ht.unit,← G.cycle_push pa,
      G.push_affine pa ha.affine (mapsTo_dimLE _ _) ht.unit]
    exact (G.cycle_point rfl).symm
  rw [hx,pull_push_cut h sq pa.bproper,pull_unit (h.base sq) ht,
    Cy.push_apply hb.pt.injective,pushWeight_mono_qp hb.bproper,one_mul]
  have dv : iDim v = iDim x + d := (qmono b v).symm.trans hd
  have bu := ht.base (h.fibers.base sq)
  exact ⟨((QC.unit U).cycle_nonneg _ _).lt_of_ne' (Finsupp.mem_support_iff.mp
    ((bu.unit.cycle_support v).mpr ⟨unit_mem v,dv⟩)),fun s =>
      unit_cycle_reduced (Smooth.reduced (s.base sq) w.reduced) bu v dv⟩

variable (k) in
lemma qpCycleAPI : QPCycleAPI k where
  pull_cycle h _ _ hm := by
    rw [← G.cycle_cl hm,pull_gc h,
      G.pull_cl h.flat (h.fibers.dim _) hm,G.cycle_cl (hm.pull _ (h.fibers.dim _))]
  pull_pt {X _ d} h := by
    have b : Bounded (pt k) 0 := fun t => (iDim_pt t).le
    have e : (QC.unit (pt k)).cycle 0 = Cy.gen (basePt k) := by
      ext t
      rw [unit_cycle_reduced reduced_base b t (iDim_pt t),eq_basePt t,Cy.gen_self]
    rw [← e,pull_unit h b,zero_add]
  pull_smooth h _ hy := (pull_qp h.flat rfl hy).2 h.smooth
  reduced h _ := unit_cycle_reduced h

end ChowBuild
end OAI.NumberTheory.Langlands.AG
