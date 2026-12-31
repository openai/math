module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Credible
public import OAI.NumberTheory.Langlands.Prism.LossRebase
import OAI.NumberTheory.Langlands.PrismStrip

/-!
# Credit increments via rebased specialization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open Combinatorics.Langlands Langlands

variable {Z : Type} [Lattice Z] [Ranked Z] [BT Z]

section

variable {L : Type*} [CompleteLattice L] [Ranked L] {o : Z} {P : Prism L o}

private lemma excess_gap {u v : L} (h : P.Acute u v)
    {a b : ℝ} (hab : a < b) {z : Z} (hz : z ≤ P.strip a b v) :
    gap z (P.strip a b (u ⊓ v)) - gap z (P.strip a b u) ≤ P.excess u v := by
  apply le_trans _ (h.overlap_le ⟨b-a,sub_pos.mpr hab⟩)
  rw [← P.strip_meet_sub hab, sub_le_iff_le_add']
  let m := P.strip a b u ⊓ P.strip a b v
  have he : gap z (P.strip a b u) = gap z m := by
    unfold gap m
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hz)]
  have hm : P.strip a b (u ⊓ v) ≤ m :=
    le_inf (P.strip_mono _ _ inf_le_left) (P.strip_mono _ _ inf_le_right)
  have hg : rk m - rk (P.strip a b (u ⊓ v)) = gap m (P.strip a b (u ⊓ v)) := by
    rw [gap, inf_eq_right.mpr hm]
  rw [he,hg]
  exact gap_triangle ..

end

variable [RankCC Z] [MetricSpace Z] [BTMetric Z] [CompleteSpace Z] {o p : Z}
    {R : Arith} [R.Coherent] {u : R.Place} {s : Specialization u} {len : R.C → ℝ}
    {A : R.Bundle} {P : Prism A.Cut o} {Q : Prism A.Cut p}
    {ι : Type*} [Fintype ι] {x y : ι → A.Cut}

lemma PrismModel.credible (m : s.PrismModel len A P) (p : Z) :
    s.Credible len A (P.toll p) :=
  ⟨P.toll_bot _, Z, inferInstance,inferInstance,inferInstance,inferInstance,o,P,m,
    fun _ _ h => h.gain_le p⟩

lemma PrismModel.credit_eq (m : s.PrismModel len A P) (hq : P.Rebases Q)
    (hx : s.ProperLoss len A x) :
    s.credit len A (P.toll p) x = Q.loss x + ∑ i, P.toll p (x i) := by
  rw [m.proper] at hx
  rw [credit,m.loss,hq.loss hx,sub_add_cancel]

lemma PrismModel.credit_bump_gap (m : s.PrismModel len A P) (hq : P.Rebases Q)
    {i} (hy : s.ProperLoss len A y) (hb : Bump i x y)
    (he : P.toll p (x i) ≤ P.toll p (y i))
    {a b : ℝ} (hab : a < b) {z : Z} (hz : z ≤ Q.strip a b (y i)) :
    gap z (Q.strip a b (x i)) - gap z (Q.strip a b (⨆ j, x j)) ≤
      s.credit len A (P.toll p) y - s.credit len A (P.toll p) x := by
  rw [credit,credit,m.loss,m.loss]
  rw [m.proper] at hy
  have ha := hy.acute_bump hb
  have hg := excess_gap (hq.acute ha) hab hz
  rw [hq.excess ha, Prism.gain,hb.join,hy.indep.meet_single hb.le,← hy.loss_bump hb] at hg
  linarith only [he,hg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
