module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Modify
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Band
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Leverage
import OAI.NumberTheory.Langlands.Degree.DegreeProfit

/-!
# First realization on bounded slopes

Intermediate data after linearization: a functor on bounded-slope bundles,
wire embedding, top degrees, profit bounds, and a compatible embedding at
one place. We capture enough to use leverage, thus to pass this wire data
to trimmed limits preserving all rational degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Arith Place
open scoped Ac

variable [LMS.CompletionTheory.{0}]

structure Subrealization (R S : Arith) [BsClosed R] [Coherent R] [Coherent S] where
  F : RowFun R.Bs S.B
  wire : (R.wireOver R.bs.inclR.toTFun).Emb (S.wireOver F.toTFun)
  deg (A : R.Bs) : (F.bundle A).deg = (bsBundle A).deg
  profit_le (A : R.Bs) (t : ℝ) :
    (F.bundle A).degree.profit t ≤ (bsBundle A).degree.profit t
  v : R.Place
  w : S.Place
  weight : w.weight = v.weight
  src : Specialization v
  tgt : Specialization w
  sgood : src.Good
  tgood : tgt.Good
  loc : (v.system.pull R.bs.inclR).Embedding (w.system.pull F)
  loc_strip (A : Row R.Bs) (X : A.asB.bdl.Cut) (t : ℝ) (ht : 0 ≤ t) :
    loc (src.strip 0 t A.asB.bdl X).pt =
      (tgt.strip 0 t (F.row A).bdl (wire X)).pt

namespace Subrealization

variable {R S : Arith} [BsClosed R] [Coherent R] [Coherent S]
  (p : Subrealization R S) {A B : R.Bs}

abbrev cut (X : (bsBundle A).Cut) : (p.F.bundle A).Cut :=
  p.wire X

theorem cut_range (f : Mor A B) :
    p.cut (R.gen.map (R.bs.inclR.map f)).range = (S.gen.map (p.F.map f)).range := by
  have h := p.wire.app_map f ⊤
  rw [p.wire.app_top] at h
  rw [← Mor.push_top, ← Mor.push_top]
  exact h

theorem monic (f : Mor A B) (hf : (R.gen.map (R.bs.inclR.map f)).Monic) :
    (S.gen.map (p.F.map f)).Monic := by
  have h := p.wire.app_pre f ⊥
  rw [p.wire.app_bot] at h
  rw [Mor.monic_iff_ker, ← Mor.pull_bot] at hf ⊢
  exact h.symm.trans ((congrArg p.cut hf).trans p.wire.app_bot)

theorem isIso (f : Mor A B) (hf : (R.gen.map (R.bs.inclR.map f)).IsIso) :
    (S.gen.map (p.F.map f)).IsIso := by
  rw [Mor.isIso_iff, Mor.epic_iff_range] at hf ⊢
  exact ⟨p.monic f hf.1,
    (p.cut_range f).symm.trans ((congrArg p.cut hf.2).trans p.wire.app_top)⟩

theorem rk_cut (X : (bsBundle A).Cut) : rk (p.cut X) = rk X :=
  p.wire.rk_app X

theorem rank (A : R.Bs) : (p.F.bundle A).rank = (bsBundle A).rank := by
  have h := p.rk_cut (⊤ : (bsBundle A).Cut)
  rw [show p.cut ⊤ = ⊤ from p.wire.app_top, Sb.rk_top, Sb.rk_top] at h
  exact h

theorem dist_cut (X Y : (bsBundle A).Cut) :
    dist (p.cut X) (p.cut Y) = dist X Y :=
  p.wire.dist_app X Y

theorem d_le (X : (bsBundle A).Cut) :
    (bsBundle A).d X ≤ (p.F.bundle A).d (p.cut X) := by
  by_cases h : (bsBundle A).d X = ⊥
  · rw [h]; exact bot_le
  rw [← Bundle.degree_apply (p.F.bundle A)]
  apply ((p.F.bundle A).degree.usc.isClosed_preimage _).closure_subset
    (s := {x | (bsBundle A).d X ≤ (p.F.bundle A).degree x})
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨Y, g, mg, yb, hd, hr, hx⟩ :=
    (Bundle.d_ne_bot.mp h).exists_sub he (bs_boundedSlopes A)
  let B := Y.inBs yb
  let f : Mor B A := g
  have hf : (Y.map (bsBundle A) g).Monic := (Y.monic_map_iff _ _).mpr mg
  refine ⟨p.cut (Y.map (bsBundle A) g).range, ?_, ?_⟩
  · rw [Set.mem_ofPred, Bundle.degree_apply]
    refine hd.trans ?_
    change ↑(bsBundle B).deg ≤ (p.F.bundle A).d (p.cut (R.gen.map (R.bs.inclR.map f)).range)
    rw [p.cut_range, ← p.deg B, ← Bundle.d_top, ← Mor.push_top]
    exact ((p.F.bundle B).integral_map (p.F.bundle A) (p.F.map f)).d_le_d_push (p.monic f hf) ⊤
  · rw [dist_cut, dist_comm]
    have : rk (Y.map (bsBundle A) g).range = Y.rank := (len R.G).rk_monic hf
    exact (rdist_of_le hx).trans_lt (by rw [this]; linarith)

theorem profit (A : R.Bs) (t : ℝ) :
    (p.F.bundle A).degree.profit t = (bsBundle A).degree.profit t := by
  refine le_antisymm (p.profit_le A t) ((bsBundle A).degree.profit_le fun X => ?_)
  refine le_trans ?_ ((p.F.bundle A).degree.net_le_profit t (p.cut X))
  rw [Degree.net, Degree.net, rk_cut]
  exact add_le_add_left (p.d_le X) _

end Subrealization

section
omit [LMS.CompletionTheory]

private theorem profit_change_le {R : Arith} [Coherent R] {A B : R.Bundle}
    (i : IsoA A.gen B.gen) (h : A.form.reframe i = B.form) (t : ℝ) :
    A.degree.profit t ≤ B.degree.profit t := by
  refine A.degree.profit_le (fun X => le_trans ?_ (B.degree.net_le_profit t (i.hom.push X)))
  have hr : rk (i.hom.push X) = rk X := (len R.G).sb_push_monic i.hom_monic _
  rw [Degree.net, Degree.net, hr, Bundle.degree_apply, Bundle.degree_apply, ← A.d_form,
    ← B.d_form, ← h, Form.d_reframe_push]

theorem profit_change {R : Arith} [Coherent R] {A B : R.Bundle}
    (i : IsoA A.gen B.gen) (h : A.form.reframe i = B.form) (t : ℝ) :
    A.degree.profit t = B.degree.profit t :=
  le_antisymm (profit_change_le i h t)
    (profit_change_le i.symm (by rw [← h, ← Form.reframe_trans]; simp) t)

end

namespace Subrealization

variable {R S : Arith} [BsClosed R] [Coherent R] [Coherent S]
  (p : Subrealization R S)

attribute [local instance] sgood tgood

theorem modified_profit (A : Row R.Bs) {x : p.v.Lat A.asB.bdl}
    {y : p.w.Lat (p.F.row A).bdl} (h : p.loc x.pt = y.pt) (hx : 0 ≤ x) (t : ℝ) :
    y.form.rep.degree.profit t = x.form.rep.degree.profit t := by
  obtain ⟨B, f, i, hi, he⟩ := positive_modification A x hx
  have hs : A.Same B := A.asB.bdl_same B.asB
  let j := (p.isIso f (hi.symm ▸ i.hom_isIso)).iso
  have he' := local_form p.loc hs f p.weight
    (fun Z => p.deg Z.obj) h i hi j rfl he
  calc
    _ = (p.F.row B).bdl.degree.profit t :=
      profit_change (A := y.form.rep) j (by rw [Form.form_rep]; exact he') t
    _ = B.asB.bdl.degree.profit t := p.profit _ _
    _ = _ := (profit_change (A := x.form.rep) i (by rw [Form.form_rep]; exact he) t).symm

private theorem leveraged (A : Row R.Bs) (X : A.asB.bdl.Cut) (t : ℝ) (ht : 0 ≤ t) :
    p.tgt.leveraged (p.F.row A).bdl (p.cut X) t = p.src.leveraged A.asB.bdl X t := by
  have hh : 0 ≤ 2*t/p.v.weight := div_nonneg (by positivity) p.v.weight_pos.le
  rw [Specialization.leveraged, Specialization.leveraged, p.rk_cut, p.weight]
  refine congrArg (· - _) (p.modified_profit A (p.loc_strip A X _ hh) ?_ _)
  apply le_trans _ (p.src.strip_lower _ _ _ _)
  rw [min_eq_left hh]
  apply le_of_eq
  apply Lat.ext
  simp

omit [LMS.CompletionTheory] [BsClosed R] [Coherent R] in
private theorem cut_eq_top {A : R.Bundle} (ha : A.rank ≤ 0) (X : A.Cut) : X = ⊤ := by
  apply rdist_eq_zero.mp
  apply le_antisymm _ (rdist_nonneg ..)
  rw [rdist_of_le le_top, Sb.rk_top, sub_nonpos]
  refine ha.trans ?_
  exact (Sb.rk_bot _).symm.trans_le (rk_mono bot_le)

/-- Quantitative transport of an upper support. -/
theorem d_le_add (A : R.Bs) (X : (bsBundle A).Cut) (d ε t : ℝ)
    (ht : 0 ≤ t) (hx : (bsBundle A).d X = d)
    (h : ∀ Y, (bsBundle A).d Y ≤ ↑(d + ε + t * dist Y X))
    (Z : (p.F.bundle A).Cut) :
    (p.F.bundle A).d Z ≤ ↑(d + 2*ε + t * dist Z (p.cut X)) := by
  rcases le_or_gt (bsBundle A).rank 0 with hz|ha
  · have h0 := h X
    rw [hx, dist_self, mul_zero, add_zero, EReal.coe_le_coe_iff] at h0
    rw [cut_eq_top hz X, Bundle.d_top, EReal.coe_eq_coe_iff] at hx
    rw [cut_eq_top ((p.rank A).trans_le hz) Z, Bundle.d_top, EReal.coe_le_coe_iff, p.deg, hx]
    linarith [mul_nonneg ht (dist_nonneg (x := ⊤) (y := p.cut X))]
  · let a := ((bsBundle A).row ha).asBs (bs_boundedSlopes A)
    refine (p.tgt.d_le_leveraged _ ht (p.cut X) Z).trans ?_
    rw [EReal.coe_le_coe_iff]
    exact add_le_add_left ((p.leveraged a X t ht).trans_le
      (p.src.leveraged_le _ ht X d ε hx h)) _

end Subrealization
end OAI.NumberTheory.Langlands.ArithmeticIntersections
