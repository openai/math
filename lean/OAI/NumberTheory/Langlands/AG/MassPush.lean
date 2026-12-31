module

public import OAI.NumberTheory.Langlands.AG.ChowLocalDegree
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.ChowDegree
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! Proper push over isolated points. -/

public section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space Set

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ChowModelAPI k] [FlatBasic k]
  {X Y : Space k} [Good X] [Good Y] {f : X ⟶ Y}

lemma massAt_push_chDeg (hf : BProper f)
    {y : pt k ⟶ Y} (hy : IsOpen ({bpt y} : Set Y.Pt))
    {V : Space k} {r : V ⟶ locus {bpt y}} {i : V ⟶ X}
    (s : IsPullback r i (locus.incl _) f) (a : CH X) :
    massAt (bpt y) (push f a) = chDeg _ ((flatOp i).eval a) := by
  have j : OpenImm (locus.incl {bpt y}) := openImm_onSet hy
  have w := j.bsmooth.flat
  have := w.rep.source
  have := (w.base s).rep.source
  -- Properness as for massPos in LocalPos:
  have h : BProper (toPt (locus {bpt y})) := by
    let p := locus.lift y (t := {bpt y}) fun x => by rw [eq_basePt x]; rfl
    refine UniversallyClosed.bproper (.of_surjective (f := p) ?_ ?_) (.of_good _)
    · rw [Subsingleton.elim (p ≫ _) (𝟙 _)]
      exact ClosedImm.universallyClosed (.of_isIso _)
    · intro x
      refine ⟨_, j.injective (?_ : ptMap _ (bpt p) = _)⟩
      exact (show _ = bpt y from locus.mem (bpt p)).trans (show _ = bpt y from locus.mem x).symm
  rw [massAt_eq,Op.eval, Op.natural _ s _ hf (Category.comp_id _)
    (Category.comp_id _) s.w,flatOp_act w,chDeg_push (hf.base s.flip) h]

lemma massAt_push_hit (hf : BProper f)
    {y : pt k ⟶ Y} (hy : IsOpen ({bpt y} : Set Y.Pt))
    (hit : ∀ x, ptMap f x = bpt y) (a : CH X) :
    massAt (bpt y) (push f a) = chDeg X a := by
  let p := locus.lift f (t := {bpt y}) hit
  have s : IsPullback p (𝟙 X) (locus.incl _) f := by
    refine .mk' rfl (fun _ _ _ _ e => e) ?_
    intro Z r i hi
    refine ⟨i,(cancel_mono (locus.incl _)).mp ?_,rfl⟩
    exact hi.symm
  rw [massAt_push_chDeg hf hy s,flatOp_id,Op.unit_eval]

variable [CycleAPI k]

lemma massAt_push_miss (hf : BProper f)
    {y : pt k ⟶ Y} (hy : IsOpen ({bpt y} : Set Y.Pt))
    (miss : ∀ x, ptMap f x ≠ bpt y) (a : CH X) :
    massAt (bpt y) (push f a) = 0 := by
  have j : OpenImm (locus.incl {bpt y}) := openImm_onSet hy
  have s := (locus.pb f {bpt y}).flip
  rw [massAt_push_chDeg hf hy s]
  have := (j.bsmooth.base s).rep.source
  suffices ∀ c : CH (locus (ptMap f ⁻¹' {bpt y})), chDeg _ c = 0 from this _
  intro c
  induction c using ch_induction with
  | cl x => exact (miss _ (locus.mem x)).elim
  | _ => simp_all only [map_zero,map_add,map_smul,add_zero,smul_zero]

omit [Orientation k] [FlatBasic k] in
lemma massAt_point_closed (x : pt k ⟶ X) : IsClosed {bpt x} := by
  have := CycleAPI.t0 X
  refine isMax_iff_closed.mp fun z hz => ?_
  by_contra hn
  have h := iDim_lt (CycleAPI.dim_finite X) (lt_of_le_not_ge hz hn)
  have a : iDim (bpt x) ≤ 0 := (CycleAPI.ptMap_le x _).trans (iDim_pt _).le
  exact (iDim_nonneg z).not_gt (h.trans_le a)

open Classical in
lemma massAt_push_cl (hf : BProper f) {y : pt k ⟶ Y} (hy : IsOpen ({bpt y} : Set Y.Pt))
    (x : X.Pt) :
    massAt (bpt y) (push f (cl X x)) =
      if ptMap f x = bpt y then chDeg _ (ChowBM.germ x) else 0 := by
  have c := locus.proper (isClosed_closure (s := {x}))
  rw [cl,← push_comp c hf]
  split
  · rename_i h
    apply massAt_push_hit (c.comp hf) hy
    intro z
    rw [ptMap_comp]
    exact closure_minimal (t := ptMap f ⁻¹' {bpt y}) (singleton_subset_iff.mpr h)
      ((massAt_point_closed y).preimage (continuous_ptMap f)) (locus.mem z)
  · rename_i h
    apply massAt_push_miss (c.comp hf) hy
    intro z
    rw [ptMap_comp]
    exact closure_minimal (t := ptMap f ⁻¹' {bpt y}ᶜ) (singleton_subset_iff.mpr h)
      (hy.isClosed_compl.preimage (continuous_ptMap f)) (locus.mem z)

universe u

lemma massAt_push (hf : BProper f)
    {y : pt k ⟶ Y} (hy : IsOpen ({bpt y} : Set Y.Pt))
    {ι : Type u} [Fintype ι] (x : ι → (pt k ⟶ X))
    (hi : Function.Injective (bpt ∘ x))
    (hs : ptMap f ⁻¹' {bpt y} = range (bpt ∘ x))
    (a : CH X) :
    massAt (bpt y) (push f a) = ∑ i, massAt (bpt (x i)) a := by
  classical
  have ho (i : ι) : IsOpen ({bpt (x i)} : Set X.Pt) := by
    have hr := hy.preimage (continuous_ptMap f)
    rw [hs] at hr
    let d := ⋃ j : {j // j ≠ i}, ({bpt (x j)} : Set X.Pt)
    have hd : IsClosed d := isClosed_iUnion_of_finite fun _ => massAt_point_closed _
    suffices range (bpt ∘ x) \ d = {bpt (x i)} from this ▸ hr.sdiff hd
    ext z
    constructor
    · rintro ⟨⟨j,rfl⟩,hn⟩
      obtain rfl : j = i := by
        by_contra g; exact hn (mem_iUnion.mpr ⟨⟨j,g⟩,rfl⟩)
      rfl
    · rintro (rfl : z = _)
      refine ⟨⟨i,rfl⟩,fun h => ?_⟩
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact j.property (hi hj).symm
  induction a using ch_induction with
  | zero => simp
  | add _ _ p q => simp only [map_add,Finset.sum_add_distrib,p,q]
  | smul _ _ p => simp only [map_smul,← Finset.smul_sum,p]
  | cl z =>
    have e (i) : massAt (bpt (x i)) (cl X z) =
        if z = bpt (x i) then chDeg _ (ChowBM.germ z) else 0 := by
      simpa only [push_id,ptMap_id] using
        massAt_push_cl (BProper.id X) (ho i) z
    rw [massAt_push_cl hf hy]
    simp_rw [e]
    split
    · rename_i h
      obtain ⟨i,hz⟩ := (hs.le h : z ∈ _)
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i),ite_eq_left (show z = bpt (x i) from hz.symm)]
      exact fun j _ h => ite_eq_right (fun g => h (hi (hz.trans g)).symm)
    · rename_i h
      exact (Finset.sum_eq_zero (fun i _ => ite_eq_right (fun g => h (hs.ge ⟨i,g.symm⟩)))).symm

end OAI.NumberTheory.Langlands.AG
