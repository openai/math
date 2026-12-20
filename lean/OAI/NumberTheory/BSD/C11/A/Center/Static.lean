module

public import OAI.NumberTheory.BSD.C11.A.Center.Calibration
public import OAI.NumberTheory.BSD.C11.A.Center.Bonus
public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C05.Energy.Limit.Tail
import OAI.NumberTheory.BSD.C11.G.VectorGrades
import OAI.NumberTheory.BSD.C05.Energy.Grad.Transport
import OAI.NumberTheory.BSD.Prob.Degree.Ops
import OAI.NumberTheory.RankCircuits.Cash

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD

open ShaFiniteness HeckeWeil.AR Paints QHerm
open scoped RealInnerProductSpace

namespace Degree

variable {L M : Type*} [RankLat L] [RankLat M]

private lemma density_shift_le (D : Degree L) (y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    D.tailDensity (2*s) ≤ (D.shift (-y)).tailDensity s + total L * max (|y| - s) 0 := by
  have hm := le_max_left (|y| - s) (0:ℝ)
  have h0 := le_max_right (|y| - s) (0:ℝ)
  rw [tailDensity, tailDensity, call_shift, put_shift, sub_neg_eq_add, sub_neg_eq_add]
  rcases le_total 0 y with hp|hn
  · rw [add_right_comm]
    refine add_le_add (D.call_le (fun x hx => ?_))
      (D.monotone_put (by linarith only [hp,hs]))
    cash only [D.le_call hx (s+y), le_abs_self y, hm, h0, len_nonneg x, len_le_total x]
  · rw [add_assoc]
    refine add_le_add (D.antitone_call (by linarith only [hn,hs]))
      (D.put_le (fun x hx => ?_))
    cash only [D.le_put hx (-s+y), neg_le_abs y, hm, h0, len_nonneg x, len_le_total x]

private lemma density_pi {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, RankLat (A i)]
    (D : ∀ i, Degree (A i)) (t : ℝ) :
    (pi D).tailDensity t = ∑ i, (D i).tailDensity t := by
  simp only [tailDensity, put_eq, call_pi, d_pi_top, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [-len_top, total, WProd.len_eq]

private lemma FullEmbedding.density {D : Degree L} {E : Degree M} {f}
    (h : D.FullEmbedding E f) (t : ℝ) :
    E.tailDensity t = D.tailDensity t := by
  rw [tailDensity, tailDensity, put_eq, put_eq, h.call, total, ← h.embed.top,
      h.d, h.embed.len_eq, one_mul]
  rfl

variable {C : Stage} [C.Full] {X Y : C.Obj}
variable {ι : Type} [PartialOrder ι] [Fintype ι]

private lemma Grades.density_compare {d : Degree X.Cut} {e f : Degree Y.Cut}
    {m : Mural ι X Y} {q : ι → ℝ} (he : d.Grades e m 0) (hf : d.Grades f m q)
    {s : ℝ} (hs : 0 ≤ s) :
    e.tailDensity (2*s) ≤ f.tailDensity s + ∑ i, total (m.net.grading.Cell i) *
      max (|q (m.net.idxEquiv.symm i)| - s) 0 := by
  rw [he.fullEmbedding_linearEmb_zero.density, hf.fullEmbedding_linearEmb.density,
    graded, density_pi, density_pi, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => density_shift_le _ _ hs

end Degree

namespace QDegree
variable {κ : Type} [Fintype κ] (β : Set.Ioc (0:ℝ) 1)

set_option backward.isDefEq.respectTransparency false in
private lemma finite_graded_of_probe {L : Type*} [RankLat L] {D : QDegree κ L}
    {g : Grading L} {hg : D.GradingRegular g}
    (h : ∀ x, ((D.probe x).graded hg).Finite) :
    ((D.real β).graded hg).Finite := by
  intro W hw
  induction W, hw using (qPaint κ β).test_induction with
  | probe j x =>
    cases j
    rw [MatrixDegree.view_graded _ ((qPaint κ β).probe_nonneg () x)]
    simpa only [view_real_probe] using h (QCol.realEquiv.symm x)
  | add V W hv hw ih ik =>
    rw [← MatrixDegree.ok_bare _ hv] at ih
    rw [← MatrixDegree.ok_bare _ hw] at ik
    rw [← MatrixDegree.ok_bare _ (add_nonneg hv hw), bare_add]
    exact ih.add ik

namespace Grades
variable {C : Stage} [C.Full] {X Y : C.Obj} {ι : Type} [PartialOrder ι] [Fintype ι]
variable {m : Mural ι X Y} {D : QDegree κ X.Cut} {E : QDegree κ Y.Cut}
variable {q : ι → QHerm κ}

private lemma view (h : D.Grades E m q) {W} (hw : 0 ≤ W) :
    ((D.real β).view W).Grades ((E.real β).view W) m (fun i => ⟪wash W,q i⟫) := by
  rw [show (fun i => ⟪wash W,q i⟫) = (fun i => ⟪q i,wash W⟫) from funext fun _ => real_inner_comm ..]
  rw [D.view_real hw, E.view_real hw]
  exact h _ _

private lemma view_zero (h : D.Grades E m 0) {W} (hw : 0 ≤ W) :
    ((D.real β).view W).Grades ((E.real β).view W) m 0 := by
  simpa [Pi.zero_def] using h.view β hw

private lemma embed_graded (h : D.Grades E m 0) {hg : D.GradingRegular m.net.grading} :
    ((D.real β).graded hg).FullEmbedding (E.real β) m.linearEmb := by
  obtain ⟨_,he⟩ := C11.G.graded_embed (fun _ => h.view_zero β)
  exact he

set_option backward.isDefEq.respectTransparency false in
private lemma embed_adjusted (h : D.Grades E m q) {hg : D.GradingRegular m.net.grading} :
    (D.adjusted β hg (q ∘ m.net.idxEquiv.symm)).FullEmbedding (E.real β) m.linearEmb := by
  apply MatrixDegree.fullEmbedding_of_view
  intro W hw
  simp only [adjusted, MatrixDegree.view_pi _ hw, MatrixDegree.view_shift _ hw,
    MatrixDegree.view_cell _ hw, Paint.dot_neg_right, ← wash_inner]
  exact (h.view β hw).fullEmbedding_linearEmb

end Grades
end QDegree

namespace C11.Pick

variable {C : Stage} [C.Tensor] [C.Full] {ℓ : Type} (P : Pick C ℓ)

/-- The static estimate for a Pick. Parameters are kept shape-only to
facilitate the passage to limits. -/
structure Static (β : Set.Ioc (0:ℝ) 1) (w : Shape (Fin 2)) (k : ℕ)
    {L : Type 1} [RankLat L] (raw ctr : QDegree w.axis L)
    (fee : QCol w.axis → ℝ) (e : (qPaint w.axis β).Euler) : Prop where
  size : total L = k
  original : (raw.real β).EI ((P.euler w k).asEuler β)
  shifted : (ctr.real β).EI e
  diag (x) : e (qTest β x) (qTest β x) = fee x
  lower (r s u v) :
    P.wordCalib w β k r s ≤
    e ((qPaint w.axis β).peg ⟨(), r, u⟩) ((qPaint w.axis β).peg ⟨(), s, v⟩)
  upper (r) :
    (ctr.probe (QCol.e r)).energy ≤ k * (P.wordVar w (QCol.e r)).toReal / 2
  tail {W} (hw : 0 ≤ W) {s} (hs : 0 ≤ s) :
    ((raw.real β).view W).tailDensity (2*s) ≤
      ((ctr.real β).view W).tailDensity s +
        ∑ j, k * P.wordWt w j * max (|⟪wash W,P.wordShift w j⟫| - s) 0

namespace Good

variable [C.TensorFlat] [C.TensorVol] {P} {β : Set.Ioc (0:ℝ) 1} (h : P.Good β)
include h

section Sheet

variable (b : Book P.mural) (w : Duo P.X P.Y (Fin 2))
    {s : Sheet w.left.obj} {t : Sheet w.right.obj}
    {e : s.idx ≃ t.idx} {n : Mural (w.idx → P.L) s.obj t.obj}
    (hc : (b.mur w).Columns s t e n)
include hc

private lemma probe_finite [DraftAPI] (x : QCol w.axis) :
    ((((P.initial.col w.left).d s).probe x).graded
      (g := n.net.grading) (h.column_regular b w hc)).Finite := by
  simp only [P.initial_d, QDegree.probe_rebase]
  exact h.finite_graded_original b w hc _

private lemma lifted [DraftAPI] :
    ((P.initial.col w.left).d s).Lifted β (P.euler w (Nat.card t.idx))
      (h.column_regular b w hc) := by
  rw [← Nat.card_congr e, P.euler_eq_rebase h.blue w.left]
  refine QDegree.Lifted.rebase ?_ _
  refine (h.blue.bonus _ _).lifted ?_
  exact (QDegree.finite_graded_of_probe β (h.finite_graded_original b w hc)).usable

private lemma column_shift (i : n.net.grading.I) (hi : 0 < total (n.net.grading.Cell i)) :
    P.wordShift w (n.net.idxEquiv.symm i) =
      ofReal (re (((P.initial.col w.left).d s).cellMean n.net.grading i)) := by
  rw [P.wordShift_eq, h.column_cellMean b w hc i hi]

section
variable {e' : (qPaint w.axis β).Euler}
    (ho : ((P.initial.col w.left).d s).OffsetFormula β n.net.grading
      (P.euler w (Nat.card t.idx)) (P.wordShift w ∘ n.net.idxEquiv.symm) e')
include ho

private lemma offset_diag (x) :
    e' (qTest β x) (qTest β x) = P.lightFee β w.right t x := by
  rw [ho, ← h.cost_eq_lightFee b w hc x, Bridge.cost, P.initialFee_eq h.blue,
      Nat.card_congr e, Finset.mul_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [QDegree.offset_self, QDegree.cellMean_probe, mul_left_comm]
  rfl

private lemma offset_lower (r r' u v) :
    P.wordCalib w β (Nat.card t.idx) r r' ≤
      e' ((qPaint w.axis β).peg ⟨(), r, u⟩) ((qPaint w.axis β).peg ⟨(), r', v⟩) := by
  refine le_trans ?_ (ho.lower (h.column_shift b w hc) ..)
  exact le_of_eq (congrArg (_ - ·) (sum_cell b w hc fun _ _ => rfl).symm)

end

variable {raw ctr : QDegree w.axis t.obj.Cut}
    (hr : ((P.initial.col w.left).d s).Grades raw n 0)
    (hs : ((P.initial.col w.left).d s).Grades ctr n (P.wordShift w))

include hs in
private lemma upper [DraftAPI] (r : w.axis) :
    (ctr.probe (QCol.e r)).energy ≤
      Nat.card t.idx * (P.wordVar w (QCol.e r)).toReal / 2 := by
  let y := QCol.e r
  rw [le_div_iff₀' zero_lt_two, (hs.probe y).fullEmbedding_linearEmb.energy]
  change 2 * (Degree.gShift (((P.initial.col w.left).d s).probe y)
    (g := n.net.grading) (h.column_regular b w hc)
    (fun i => -(P.wordShift w (n.net.idxEquiv.symm i)).eval y)).energy ≤ _
  rw [Degree.energy_gShift (h.probe_finite b w hc y), Finset.sum_eq_zero, add_zero]
  · exact h.gradeVar_toReal b w hc y
  · intro i _
    obtain he|hpos := (total_nonneg (n.net.grading.Cell i)).eq_or_lt
    · rw [← he, zero_mul]
    · unfold y
      rw [QDegree.cellMean_probe, h.column_shift b w hc i hpos,
        eval_e, eval_e, diag, diag, ofReal_apply, Quaternion.re_coe, re_apply, add_neg_cancel,
        zero_pow (by decide), mul_zero]

include hr hs

private lemma sheet [DraftAPI] [GradeTheory] :
    ∃ e', P.Static β w (Nat.card t.idx) raw ctr (P.lightFee β w.right t) e' := by
  have hg := h.column_regular b w hc
  obtain ⟨e',hei,ho⟩ := (h.lifted b w hc).adjusted (P.wordShift w ∘ n.net.idxEquiv.symm)
  refine ⟨e', {
    size := ?_
    original := ?_
    shifted := (hs.embed_adjusted β).ei_iff.mpr hei
    diag := h.offset_diag b w hc ho
    lower := h.offset_lower b w hc ho
    upper := h.upper b w hc hs
    tail := ?_
  }⟩
  · let := Fintype.ofFinite t.idx
    have ev : total t.obj.Cut = ∑ _ : t.idx, w.right.obj.vol :=
      t.repr.vol_eq.trans (Stage.Obj.vol_pi _)
    simp [ev, w.right.obj_vol_one h.vol_Y, Nat.card_eq_fintype_card]
  · rw [← Nat.card_congr e]
    apply (hr.embed_graded β (hg := hg)).ei_iff.mpr
    exact (P.initial_ei h.blue w.left s).graded
      (QDegree.finite_graded_of_probe β (h.probe_finite b w hc)).usable
  · intro W hw z hz
    refine ((hr.view_zero β hw).density_compare (hs.view β hw) hz).trans_eq ?_
    refine congrArg₂ (· + ·) rfl
      (Fintype.sum_equiv n.net.idxEquiv.symm _ _ fun i => ?_)
    rw [total_cell b w hc]

end Sheet

lemma static [DraftAPI] [GradeTheory]
    {raw ctr : Script P.Y (Fin 2)} {b : Book P.mural}
    (hr : P.initial.Grading raw b 0) (hs : P.initial.Grading ctr b P.shift)
    (w : Word P.Y (Fin 2)) (t : Sheet w.obj) :
    ∃ e, P.Static β w (Nat.card t.idx)
      ((raw.col w).d t) ((ctr.col w).d t) (P.lightFee β w t) e := by
  let u := w.onLeft P.X
  have hc := (b.mur u).columns_sheet (.copies _ t.idx) t (.refl _)
  exact h.sheet b u hc ((hr.col_zero u).columns hc) ((hs.col u).columns hc)

end Good
end C11.Pick
end OAI.NumberTheory.BSD
