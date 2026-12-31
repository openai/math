module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Source
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Fullness, restriction and slot prices

* Restriction to a subbox is an integral epi under fullness.
* At large widths, kernel height on a box differs from slot quotient price
  by a nonnegative defect bounded by the error in fullness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A B C : R.Bundle)

def cokerDeg (f : Mor A.obj B.obj) := B.deg - R.deg f.range.obj

lemma cokerDeg_eq (f : Mor A.obj B.obj) :
    A.cokerDeg B f =
      B.deg - (A.deg - (A.d (A.map B f).ker).toReal) := by
  rw [(A.isSat_ker B f).d_eq,EReal.toReal_coe]
  have h : A.deg = R.deg f.ker.obj + R.deg f.range.obj :=
    R.deg_exact f.short_factor
  rw [h,add_sub_cancel_left]
  rfl

private lemma range_rk {f : Mor A.obj B.obj} (ep : (A.map B f).Epic) :
    R.rk f.range.obj = R.rk (⊤ : Sb B.obj).obj := by
  rw [← B.rank_fiber, A.fiber_range B,ep.range, ← B.rank_fiber, B.fiber_top]

lemma cokerDeg_nonneg {f : Mor A.obj B.obj} (ep : (A.map B f).Epic) :
    0 ≤ A.cokerDeg B f :=
  sub_nonneg.mpr ((R.deg_le_of_le le_top (range_rk A B ep)).trans (R.deg_top _).le)

private lemma le_of_range {f : Mor A.obj B.obj} (ep : (A.map B f).Epic)
    {U : Sb B.obj} (h : f.range ≤ U) :
    R.deg f.range.obj ≤ R.deg U.obj := by
  refine R.deg_le_of_le h ?_
  rw [← B.rank_fiber, ← B.rank_fiber]
  have e : B.fiber f.range = ⊤ := by rw [A.fiber_range B,ep.range]
  rw [e,top_unique (e.ge.trans (B.monotone_fiber h))]

lemma epic_of_cokerDeg {f : Mor A.obj B.obj} (ep : (A.map B f).Epic)
    (h : A.cokerDeg B f ≤ 0) : f.Epic := by
  rw [Mor.epic_iff_range]
  exact R.eq_of_le_of_deg le_top (range_rk A B ep) ((R.deg_top _).le.trans (sub_nonpos.mp h))

lemma cokerDeg_le_pre {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
    (ep : (A.map C (f ≫ₐ g)).Epic) :
    B.cokerDeg C g ≤ A.cokerDeg C (f ≫ₐ g) := by
  refine sub_le_sub_left (le_of_range _ _ ep ?_) _
  rw [Mor.range_seq, ← g.push_top]
  exact g.push_mono le_top

lemma cokerDeg_post_le {f : Mor A.obj B.obj} {g : Mor B.obj C.obj}
    (ep : (A.map B f).Epic) (eg : g.Epic) :
    A.cokerDeg C (f ≫ₐ g) ≤ A.cokerDeg B f := by
  have l : f.range ≤ g.pull (f ≫ₐ g).range := Mor.push_le_iff.mp (Mor.range_seq ..).ge
  have i := le_of_range _ _ ep l
  have t := R.deg_pull_of_epic eg ⊤
  rw [R.deg_pull_of_epic eg] at i
  rw [Mor.pull_top,R.deg_top,R.deg_top] at t
  unfold cokerDeg Bundle.deg
  linarith only [i,t]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

open Filter Arith
open scoped Ac Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {t : Tape P L} (ht : t.Valid) {B C : Box L}
include ht

lemma cokerDeg_ev (B) {w} (hw : 0 ≤ w) :
    (t.T w).cokerDeg (t.S B w) (t.ev B w) =
      (t.S B w).deg + ((t.T w).d (t.evG B w).ker).toReal := by
  rw [Bundle.cokerDeg_eq,(ht.neutral hw).deg,zero_sub,sub_neg_eq_add]

lemma evG_eventually_epic (B : Box L) : ∀ᶠ w in atTop, (t.evG B w).Epic := by
  obtain ⟨p,hp,_⟩ := ht.exists_large 0
  filter_upwards [eventually_ge_atTop (B.age * logPrime p)] with _ hw using ht.evG_epic hp hw

lemma tendsto_cokerDeg_ev (full : t.Full) (B) :
    Tendsto (fun w => (t.T w).cokerDeg (t.S B w) (t.ev B w)) atTop (𝓝 0) :=
  (full B).congr' (by
    filter_upwards [eventually_ge_atTop 0] with _ hw using (ht.cokerDeg_ev B hw).symm)

lemma moving_ker_res (le : C ≤ B) :
    t.Moving B (fun w => (t.resG B C w).ker) where
  rat _ := Bundle.rational_ker ..
  rad hp l := by
    rw [← Mor.ker_seq, ht.radS_resG hp le l,Mor.ker_seq,
      (ht.radSG_iso hp C l).monic.ker,Mor.pull_bot]

lemma cokerDeg_res_const (le : C ≤ B) (u w) :
    (t.S B u).cokerDeg (t.S C u) (t.res B C u) =
      (t.S B w).cokerDeg (t.S C w) (t.res B C w) := by
  have m := ht.moving_ker_res le
  let d := fun w => (t.S C w).deg
  let q := fun w => (m.quot w).deg
  have e (w) : (t.S B w).cokerDeg (t.S C w) (t.res B C w) = d w - q w := by
    unfold d q
    rw [Bundle.cokerDeg_eq,(m.rat w).deg_quot]
  have rd : RunsAt d _ := ht.runsAt_deg C
  have rq : RunsAt q _ := m.runs_quot ht
  have rate := rq.rate_eq rd (fun w =>
    sub_nonneg.mp ((Bundle.cokerDeg_nonneg _ _ (ht.resG_epic le w)).trans (e w).le))
  rw [e,e,rd u,rq u,rd w,rq w,rate]
  ring

lemma res_epic (full : t.Full) (le : C ≤ B) (u) :
    (t.res B C u).Epic := by
  apply Bundle.epic_of_cokerDeg _ _ (ht.resG_epic le u)
  refine ge_of_tendsto (ht.tendsto_cokerDeg_ev full C) ?_
  filter_upwards [eventually_ge_atTop 0,ht.evG_eventually_epic C] with w hw ep
  rw [ht.cokerDeg_res_const le u w, ← ht.ev_res le hw]
  apply Bundle.cokerDeg_le_pre
  rw [ht.ev_res le hw]
  exact ep

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

open Filter
open scoped Topology ENNReal

include ht

lemma height_ne_top_iff (hw : 0 ≤ w) (f) :
    l.source.height w f ≠ ⊤ ↔ (t.T w).Rational (l.kernel w f) := by
  have nz : ENNReal.ofReal l.source.mult ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ht.mult_pos
  rw [KernelSource.height_of_nonneg _ hw,Ne,ENNReal.div_eq_top,EReal.toENNReal_eq_top_iff,
    EReal.neg_eq_top_iff, and_iff_left ENNReal.ofReal_ne_top,
    or_iff_right (fun h => nz h.2)]
  exact Bundle.d_ne_bot

lemma height_toReal (hw : 0 ≤ w) (f) :
    (l.source.height w f).toReal =
      - ((t.T w).d (l.kernel w f)).toReal / t.mult := by
  rw [KernelSource.height_of_nonneg _ hw, ENNReal.toReal_div,
    ENNReal.toReal_ofReal ht.mult_pos.le,EReal.toReal_toENNReal
      (EReal.neg_nonneg.mpr ((ht.neutral hw).nonpos _)),EReal.toReal_neg_eq]

variable [LengthComplete R.G]
include hl

lemma Regular.height_ne_top (r : l.Regular f) (hw : 0 ≤ w) :
    l.source.height w f ≠ ⊤ :=
  (height_ne_top_iff ht hw _).mpr (r.kernel_rat hl ht hw)

lemma Interpolates.height_ne_top_iff (i : l.Interpolates) (hw : f.mass < w) :
    l.source.height w f ≠ ⊤ ↔ l.Regular f :=
  (Label.height_ne_top_iff ht ((mass_nonneg _).trans hw.le) _).trans
    (i.kernel_rat_iff hl ht hw)

namespace Regular

omit hl ht [LengthComplete R.G] in
/-- Evaluation to a slot quotient bundle. -/
def evQuot (r : l.Regular f) (B w) : Mor (t.T w).obj (r.quot B w).obj :=
  t.ev B w ≫ₐ (r B w).quotProj

variable (r : l.Regular f)

omit hl ht [LengthComplete R.G] in
abbrev evQuotG (B w) := (t.T w).map (r.quot B w) (r.evQuot B w)

omit hl ht [LengthComplete R.G] in
lemma evQuotG_eq (B w) :
    r.evQuotG B w = t.evG B w ≫ₐ (l.slotK B w f).proj := by
  rw [evQuotG,evQuot,(t.T w).map_seq (t.S B w) (r.quot B w),(r B w).map_quotProj]

lemma ker_evQuotG (hw : 0 ≤ w) (B : Box L) :
    (r.evQuotG B w).ker = l.kernel w (f ⊓ B.profile) := by
  rw [r.evQuotG_eq,Mor.ker_seq,Sb.ker_proj,hl.kernel_clip ht hw]

lemma epic_evQuotG_iff (hw : 0 ≤ w) (B : Box L) :
    (r.evQuotG B w).Epic ↔ l.Interp w (f ⊓ B.profile) := by
  have h := (r.evQuotG B w).gap_gc ⊤ ⊥
  rw [Mor.push_top,Mor.pull_bot,r.ker_evQuotG hl ht hw,gap,inf_bot_eq,Sb.rk_bot,
    sub_zero,gap,top_inf_eq] at h
  have q : rk (⊤ : (r.quot B w).Cut) = _ :=
    (Sb.rk_top _).trans (r.rank_quot hl ht B w)
  rw [Interp, ← h,← q,Mor.epic_iff_range]
  exact ⟨congrArg _,fun e => eq_of_le_of_rk_ge le_top e.ge⟩

lemma qdeg_sub_height (hw : 0 ≤ w) (B) :
    l.qdeg B w f - (l.source.height w (f ⊓ B.profile)).toReal =
      (t.T w).cokerDeg (r.quot B w) (r.evQuot B w) / t.mult := by
  rw [height_toReal ht hw,Bundle.cokerDeg_eq,(ht.neutral hw).deg,
    show (t.T w).map (r.quot B w) (r.evQuot B w) = r.evQuotG B w from rfl,
    r.ker_evQuotG hl ht hw,r.deg_quot ht,sub_div,mul_div_cancel_left₀ _ ht.mult_pos.ne',
    zero_sub]

include r

lemma height_le_qdeg_clip (hw : 0 ≤ w) (i : l.Interp w (f ⊓ B.profile)) :
    (l.source.height w (f ⊓ B.profile)).toReal ≤ l.qdeg B w f := by
  rw [← sub_nonneg, r.qdeg_sub_height hl ht hw]
  exact div_nonneg (Bundle.cokerDeg_nonneg _ _
    ((r.epic_evQuotG_iff hl ht hw B).mpr i)) ht.mult_pos.le

lemma height_le_qdeg (hw : 0 ≤ w) (fit : f ≤ B.profile) (i : l.Interp w f) :
    (l.source.height w f).toReal ≤ l.qdeg B w f := by
  simpa only [inf_eq_left.mpr fit] using r.height_le_qdeg_clip hl ht hw
    (B := B) (by rwa [inf_eq_left.mpr fit])

lemma tendsto_qdeg_sub_height (full : t.Full) (B) :
    Tendsto (fun w => l.qdeg B w f - (l.source.height w (f ⊓ B.profile)).toReal) atTop (𝓝 0) := by
  have lim := (ht.tendsto_cokerDeg_ev full B).div_const t.mult
  rw [zero_div] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 0, hl.interp_eventually ht (f ⊓ B.profile)] with w hw i
    exact sub_nonneg.mpr (r.height_le_qdeg_clip hl ht hw i)
  · filter_upwards [eventually_ge_atTop 0, ht.evG_eventually_epic B] with w hw ep
    rw [r.qdeg_sub_height hl ht hw]
    exact div_le_div_of_nonneg_right
      (Bundle.cokerDeg_post_le _ _ _ ep (r B w).quotProj_epic) ht.mult_pos.le

/-- For a regular profile on one box, the constant term at infinity
is the slot price at width zero. -/
lemma tendsto_height_sub (full : t.Full) (fit : f ≤ B.profile) :
    Tendsto (fun w => (l.source.height w f).toReal - w * f.moment) atTop
      (𝓝 (l.qdeg B 0 f)) := by
  have lim := (tendsto_const_nhds (x := l.qdeg B 0 f)).sub
    (r.tendsto_qdeg_sub_height hl ht full B)
  rw [sub_zero] at lim
  refine lim.congr fun w => ?_
  rw [show l.qdeg B w f = _ from r.runs_qdeg hl ht B w,inf_eq_left.mpr fit]
  ring

end Regular

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
