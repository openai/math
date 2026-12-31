module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver.Illumine
import OAI.NumberTheory.Langlands.Prism.PrismLayer
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.Degree.HNAlgebra

/-!
# Removing the excess after specialization

Use as charge, not the charge of the specialization but that of the
possibly larger point gotten by restricting and capping after specialization.
This works since it costs at least as much on all increments. Thus we can
use end-point contraction to rule out excess, then obtain agreement of bills.
-/

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver

open ScorePair

section
variable {X L : Type} [Lattice X] [Ranked X] [BT X] [RankCC X]
    [CompleteLattice L] [Ranked L] [CutOK L]
    {o : X} {P : Prism L o} {x : X} {a b : ℝ}

private structure Box (P : Prism L o) (x : X) (a b : ℝ) : Prop where
  lo : shift o a ≤ x
  hi : x ≤ shift o b
  pos : a ≤ b

private theorem box_send (P : Prism L o) {z : Score L} (hz : z.Bounded) :
    ∃ a b, Box P (P.send z) a b := by
  have sends := P.sends_bounded hz
  obtain ⟨a,b,h,hb⟩ := hz
  exact ⟨_,_, (P.sends_constant _).mono sends h, sends.mono (P.sends_constant _)
    (hb.trans (Score.constant_mono (le_max_left ..))), le_max_right ..⟩

variable {D : Degree L} {n : ℝ}

private theorem Box.eq (h : Box P x a b) (v) : P.J (.ind v) x = P.fee x a b v :=
  P.J_ind h.pos h.lo h.hi v

private theorem Box.full (h : Box P x a b) : P.J (.ind ⊤) x = rk x - rk o := by
  rw [h.eq, P.fee_top h.pos h.hi]

private theorem Box.cap (h : Box P x a b) (hn : 0 ≤ n) (hd : D.Neutral) (v) :
    D v + ↑(n * P.J (.ind v) x) ≤ ↑(n * b * rk v) := by
  refine (add_le_of_nonpos_left (hd.1 v)).trans ?_
  rw [mul_assoc, h.eq, EReal.coe_le_coe_iff]
  refine mul_le_mul_of_nonneg_left ?_ hn
  simpa [P.fee_bot h.lo] using (P.fee_mono_bounds x h.pos (bot_le (a := v))).2

private theorem Box.bounded (h : Box P x a b) (hn : 0 ≤ n) (hd : D.Neutral)
    {D' : Degree L} (h' : P.Adjusts D n x D') : D'.hn.Bounded := by
  refine ⟨n*a, n*b, (D'.constant_le_hn_iff _).mpr (fun v => ?_),
    (D'.hn_le_constant_iff _).mpr (fun v => (h' v).trans_le (h.cap hn hd v))⟩
  rw [h' v, sub_eq_add_neg, EReal.coe_add, Degree.coe_total, h' ⊤, h.eq, h.eq,
    add_assoc, ← EReal.coe_add, mul_assoc, ← sub_eq_add_neg, ← mul_sub]
  apply add_le_add
  · rw [hd.2]
    exact hd.1 _
  · apply EReal.coe_le_coe_iff.mpr
    apply mul_le_mul_of_nonneg_left _ hn
    exact le_sub_comm.mpr (P.fee_mono_bounds x h.pos (le_top (a := v))).1

private theorem Box.tame (h : Box P x a b) (hn : 0 ≤ n) (hd : D.Neutral) :
    Tame (fun v => D v + ↑(n * P.J (.ind v) x)) := by
  let := Ranked.metricSpace L
  let q (v : L) := n * P.J (.ind v) x
  have hc : Continuous q := continuous_const.mul
    ((P.continuous_fee x h.pos).congr (fun v => (h.eq v).symm))
  refine ⟨?_, _, h.cap hn hd⟩
  intro v a hva
  have ha : D v < ↑(a - q v) := by
    rw [← not_le, ← (EReal.addLECancellable_coe (q v)).add_le_add_iff_right, ← EReal.coe_add,
      sub_add_cancel, not_le]
    exact hva
  obtain ⟨d,hvd,hda⟩ := EReal.exists_between_coe_real ha
  have ht : q v < a - d := by linarith [EReal.coe_lt_coe_iff.mp hda]
  apply Metric.eventually_nhds_iff.mp
  filter_upwards [D.usc v d hvd, (hc.tendsto v).eventually (gt_mem_nhds ht)] with u hu hu'
  exact (add_le_add_left hu.le _).trans (by
    rw [← EReal.coe_add]; exact EReal.coe_le_coe_iff.mpr (by linarith))

end

variable {I : Type} {U : UFrame I} {S : I → Type} {c : I → ℝ} {L M : Type}
    [∀ i, CompleteLattice (S i)] [∀ i, Ranked (S i)] [∀ i, CutOK (S i)]
    [CompleteLattice L] [Ranked L] [CutOK L] [CompleteLattice M] [Ranked M] [CutOK M]
    {k : ∀ i, S i}
    (T : RankLimit U (fun i => RankIcc (bot_le : ⊥ ≤ k i)) c M)
    (R : Receiver L M) (H : ∀ i, Score L → Score (S i))
    (D : Degree L) (E : ∀ i, Degree (S i)) (F : Degree M)

variable {X Y : Type} {G : I → Type}
    [Lattice X] [Ranked X] [BT X]
    [Lattice Y] [Ranked Y] [BT Y]
    [∀ i, Lattice (G i)] [∀ i, Ranked (G i)] [∀ i, BT (G i)]
    {o : X} {p : Y} {w : ∀ i, G i}
    (P : Prism L o) (V : ∀ i, Prism (S i) (w i)) (Q : Prism M p)

variable {T R H D E F P V Q} [RankCC X] [RankCC Y]

/-- If `x` is the capped limit of restricted specializations for a
bounded paired input, with increment lower bound (Revenue),
then it equals the specialization of the signal. Local charges
agree on finite-cost paired cuts. -/
public theorem Audition.lock (A : Audition T R H D E F)
    {n : ℝ} (hn : 0 < n) (hi : Illumine U H D E P V n)
    {z z'} (hz : R.pair.rel z z')
    {x : Y} (hlo : Q.send z' ≤ x)
    {a b : ℝ} (hb : a ≤ b) (ha' : shift p a ≤ x) (hb' : x ≤ shift p b)
    (hr : T.Revenue
      (fun i v => (V i).J (.ind v.val) ((V i).send (H i z))) (fun v => Q.J (.ind v) x)) :
    Q.send z' = x ∧
    ∀ u v, R.pair.cut u v → D u ≠ ⊥ →
      Q.J (.ind v) (Q.send z') = R.pair.ratio * P.J (.ind u) (P.send z) := by
  obtain ⟨_,_,hp⟩ := box_send P hz.bounded.1
  have sends := Q.sends_bounded hz.bounded.2
  have hq : Box Q x a b := ⟨ha', hb', hb⟩
  obtain ⟨D',hD',hadj⟩ := hi _ hz.bounded.1
  have left := hp.bounded hn.le A.left hD'
  have right := hq.tame hn.le A.right
  have h := A.shifted (q := fun i v => n * (V i).J (.ind v) ((V i).send (H i z)))
    (hr.mul hn.le) left (hadj.mono fun i hi =>
      let ⟨_, hadj, beat⟩ := hi
      ⟨_, beat, hadj⟩)
  have ht : ↑R.pair.ratio * D' ⊤ = ↑(n * (rk (Q.send z') - rk p)) := by
    rw [hD', A.left.2, zero_add, hp.full, ← EReal.coe_mul,
      (P.sends_bounded hz.bounded.1).rk_sub, sends.rk_sub, hz.mean, mul_left_comm]
  have hend := h.endpoint_le left right
  rw [A.right.2, zero_add, hq.full, ht, EReal.coe_le_coe_iff,
    mul_le_mul_iff_right₀ hn, sub_le_sub_iff_right] at hend
  cases eq_of_le_of_rk_ge hlo hend
  refine ⟨rfl, fun u v hu hd => ?_⟩
  have hc := h.compared left right (by rw [ht, hq.full, A.right.2, zero_add])
  have he := hc.cut hu
  have hbase := A.compared.cut hu
  rw [hD', EReal.left_distrib_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr R.pair.pos.le) (EReal.coe_ne_top _), hbase] at he
  rw [← EReal.coe_toReal (D.ne_top u) hd, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff, add_right_inj,
    mul_left_comm R.pair.ratio] at he
  exact mul_left_cancel₀ hn.ne' he

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Receiver
