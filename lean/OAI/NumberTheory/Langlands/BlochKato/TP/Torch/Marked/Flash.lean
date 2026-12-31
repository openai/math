module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Green
public import OAI.NumberTheory.Langlands.Resonant
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

import OAI.NumberTheory.Langlands.AR.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.AR.ARBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.ArithBill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reed.RealizationBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Transferring a local inclusion against a marked cut

Bill identities extend by continuity to marked cuts. Thus a
depth-`H` inclusion of a slot in such a cut transfers
to depth `D < H`, retaining thickness factor 1−D/H.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Marked

open ArithmeticIntersections Filter Topology
open scoped RankMetric

variable {R : Arith} [Arith.Coherent R] [Arith.Complete R]
    {K : GField} {w : FinPlace K → ℝ}
    {S : AR w} {X : S.C} {A : Palette R K} {Y : R.Bundle}
    {P : ScorePair (Sb (S.gen X)) Y.Cut}
    {u : Sb (S.gen X)} {z : Y.Cut}
    {H : ℝ}


lemma bill
    (res : P.Resonant S X A Y)
    (v : FinPlace K) [(A.spec v).Good]
    {x y} (h : P.rel x y) (hn : 0 ≤ x) (m : Marked P u z) :
    (A.spec v).bill Y y z = P.ratio * S.bill v X x u := by
  obtain ⟨H,hH,xb⟩ := h.bounded.1.exists_inRange
  have yb := (h.inRange _ _).mp xb
  have sp : Continuous (fun u : Sb (S.gen X) => S.sp v u 0 H) := by
    apply LipschitzWith.continuous (K := H.toNNReal)
    apply LipschitzWith.of_dist_le_mul
    simpa [Real.coe_toNNReal _ hH, hH] using (fun u v' => S.dist_sp v u v' 0 H)
  have cx : Continuous (S.bill v X x) := by
    simp only [funext (S.bill_eq v X hH xb.2)]
    exact continuous_rk.comp (continuous_const.inf sp)
  have cy : Continuous ((A.spec v).bill Y y) := by
    simp only [funext ((A.spec v).bill_eq Y hH yb.2)]
    exact (continuous_rk.comp (continuous_const.inf ((A.spec v).continuous_sp ..))).div_const _
  obtain ⟨_,_,ha,hb,ab,rfl,rfl⟩ := m
  refine tendsto_nhds_unique (cy.continuousAt.tendsto.comp (tendsto_atTop_iSup hb))
    (Tendsto.congr (fun i => (res.bills v h hn (ab i)).symm) ?_)
  exact (cx.continuousAt.tendsto.comp (tendsto_atTop_iSup ha)).const_mul _


lemma post
    (res : P.Resonant S X A Y)
    (v : FinPlace K) [(A.spec v).Good]
    {x y} (h : P.rel x y) (m : Marked P u z)
    (hH : 0 ≤ H) (xb : x.InRange 0 H)
    (inclusion : S.post v X H x ≤ S.sp v u 0 H) :
    (A.spec v).post Y H y ≤ A.sp v 0 H Y z := by
  have e := m.bill res v h xb.1
  have f := (strict P.top).bill res v h xb.1
  have yb := (h.inRange _ _).mp xb
  rw [S.bill_eq v X hH xb.2, (A.spec v).bill_eq Y hH yb.2] at e f
  rw [inf_eq_left.mpr inclusion] at e
  rw [AR.sp_top, Arith.Specialization.sp_top, inf_top_eq, inf_top_eq] at f
  have rank := (div_left_inj' (A.place v).weight_pos.ne').mp (e.trans f.symm)
  exact inf_eq_left.mp (eq_of_le_of_rk_ge inf_le_left rank.ge)

/-- Duration and thickness trade. -/
lemma flash
    (res : P.Resonant S X A Y)
    (v : FinPlace K) [(A.spec v).Good]
    {d : Reed K _} {e : Reed K _} (sync : d.Sync e P)
    {r t a b : ℝ} (hd : d.Valid r a) (he : e.Valid t b)
    (m : Marked P u z)
    {f : Profile K.G} (hf : f.Step)
    (inclusion : S.sp v (d.slot f) 0 H ≤ S.sp v u 0 H)
    {D : ℝ} (pos : 0 < D) (le : D ≤ H) :
    A.sp v 0 D Y (e.slot ((1-D/H).toNNReal • f)) ≤ A.sp v 0 D Y z := by
  have hH : 0 < H := pos.trans_le le
  have xy := (sync.ramp hf).scale H
  have xb : ((d.ramp f).scale H).InRange 0 H := by
    simpa using (hd.ramp_range (f := f)).scale hH.le
  have post : S.post v X H ((d.ramp f).scale H) ≤ S.sp v u 0 H := by
    refine le_trans (iSup₂_le fun s hs => ?_) inclusion
    refine ((S.sp_strict _ _).isSub le_rfl hs.2).trans (S.sp_mono v ?_ _ _)
    rw [Score.ge_scale _ hH]
    simpa [hd.gt_ramp hf le_rfl] using (d.ramp f).ge_le_gt (div_pos hs.1 hH)
  have sent := m.post res v xy hH.le xb post
  unfold Palette.sp
  rw [← (A.spec v).slide_prefix_pull_sp pos.le le Y z,
    ← he.ge_ramp hf (div_pos pos hH), ← Score.ge_scale _ hH]
  exact (Mor.gc _ _ _).mp (le_trans (le_iSup₂_of_le D ⟨pos,le⟩ le_rfl) sent)

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Marked
