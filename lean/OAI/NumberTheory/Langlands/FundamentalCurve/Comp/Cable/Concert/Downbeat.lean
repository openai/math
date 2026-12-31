module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Fade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert.Entrance

/-! Relations and telescoping at successive tests. -/


@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ} (t : Cable B L)


open Audit
variable [Venue B] {t} {F : t.Tune} {z : ℝ}

variable {ι : Type} [Fintype ι]
namespace Concert
variable (c : Concert F ι) {a : ℝ}

abbrev sound (a) := (c.stand (a+c.d)).out (c.await a)
abbrev cut (a) := (t.late c.d (a+c.d)).pull (c.sound a)

lemma cup (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    c.sound a ≤ octave (play F) c.I (a+c.d) := by
  apply sup_le _ le_sup_left
  apply le_trans _ le_sup_right
  rw [await,onstage,←Mor.seq_push,c.map_stand (add_nonneg pa c.pos.le) l,
    signal,Mor.seq_push]
  exact Mor.push_le_range ..

lemma limit (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    c.cut a ≤ tapeNote F c.d (a-c.m) := by
  rcases le_total 0 (a-c.m) with p|p
  · rw [tapeNote,c.tune.saturated.same c.I p c.pos.le,sub_add_cancel]
    apply le_trans _ ((c.tune.law.oct c.I).tip_upper pa c.pos.le le_rfl)
    exact Mor.pull_mono _ (c.cup pa l)
  · rw [tape_full F _ p]; exact le_top


def progress (a) := rk (play F a) - rk (c.await a)

lemma size_cut (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    rk (c.cut a) = c.progress (a+c.d) - c.progress a := by
  have pd := c.pos.le
  have b := add_nonneg pa pd
  have j : a ≤ a+c.d := le_add_of_nonneg_right pd
  have k : (t.head a (a+c.d)).push (c.sound a) = play F a := by
    rw [sound,Till.out,Mor.push_sup,c.tune.law.pre pa j]
    apply sup_eq_right.mpr
    rw [await,onstage,←Mor.seq_push (t.openSlot c.I c.W),c.map_stand b l,←Mor.seq_push,t.signal_pre c.I pa j,
        Mor.push_le_iff]
    exact inf_le_right
  have w := weight (t.head a (a+c.d)) (c.sound a)
  rw [k,←t.ranL pd pa (add_comm ..),←Mor.push_pull,
    kept (t.lm pd (le_add_of_nonneg_left pa))] at w
  have e : rk (c.sound a)-rk (play F (a+c.d)) = rk (c.await a)-rk (c.await (a+c.d)) :=
    ((c.stand _).rk_out _).trans (by rw [c.spin pa j l])
  unfold cut progress
  linarith only [e,w]

abbrev miss (a) :=
  gap (c.bar.sp (t.T c.d) (c.cut a)) (c.bar.sp (t.T c.d) (c.wish a))

abbrev fee (a) := charge (t.T c.d) (c.cut a) + c.miss a

def debt (a) :=
  let x := c.await a
  charge c.stage x + c.T*rk x - c.credit x - c.weightQ a x


lemma await_rat (pa : 0 ≤ a) (l : a ≤ c.W) : c.stage.Rational (c.await a) := by
  rw [←c.spin le_rfl pa l,c.await_base]
  exact (c.stand a).paid c.beginLot.1 (ration pa (clear_play F pa))

lemma cut_bill (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    Bill (t.T c.d) (c.cut a) (charge (t.T (a+c.d)) (c.sound a)) := by
  have j : a ≤ a+c.d := le_add_of_nonneg_right c.pos.le
  have p := pa.trans j
  have h := (c.stand _).issued (c.await_rat pa (j.trans l)) (ration p (clear_play F p))
  exact bill_pull (t.neutral c.pos.le) (t.neutral p) (bill h) _

abbrev drain (a) := ∑ i, c.ν i * (c.d*c.curve i (a-c.m))

lemma pay (pa : 0 ≤ a) (l : a+c.d ≤ c.W) :
    c.fee a ≤ c.debt a - c.debt (a+c.d) + c.drain a := by
  have v : c.miss a ≤ c.overflow (a+c.d) (c.await a) :=
    c.rules.leak c.tune c.bar rfl pa c.pos.le rfl c.pm _ (c.limit pa l)
  have j : a ≤ a+c.d := le_add_of_nonneg_right c.pos.le
  have p := pa.trans j
  have y := (clear_iff (t.neutral p) _).mp (clear_play F p)
  have s := Till.settle_two (t:=c.stand _) (c.await_rat pa (j.trans l)) y.rat t.apart
    (c.glow_pay p l _) (c.fade_pay p l _) (Till.zero ..)
  rw [Till.cash,c.spin pa j l] at s

  simp only [debt,fee]
  linarith only [s,v,y.bound,(c.cut_bill pa l).bound,c.decrement pa rfl]

abbrev march (f : ℝ → ℝ) := ∑ j ∈ Finset.range c.n, f (j*c.d)

lemma ticks {j} (hj : j ∈ Finset.range c.n) : 0 ≤ j*c.d ∧ j*c.d+c.d ≤ c.W :=
  ⟨mul_nonneg (by positivity) c.pos.le,by
    have p : (j:ℝ)+1 ≤ c.n := by exact_mod_cast Finset.mem_range.mp hj
    simpa [add_mul] using mul_le_mul_of_nonneg_right p c.pos.le⟩

lemma telescope (f : ℝ → ℝ) :
    c.march (fun a => f (a+c.d)-f a) = f c.W-f 0 := by
  simpa only [Nat.cast_succ,add_mul,one_mul,Nat.cast_zero,zero_mul] using
    Finset.sum_range_sub (fun j => f (j*c.d)) c.n

lemma podium :
    c.march (fun a => rk (c.cut a)) = rk (play F c.W) + rk c.all := by
  refine (Finset.sum_congr rfl (fun j hj => c.size_cut (c.ticks hj).1 (c.ticks hj).2)).trans ?_
  apply (c.telescope c.progress).trans
  rw [progress,progress,c.await_base,c.await_end,rk_bot,zero_rank]
  ring

lemma paid :
    c.march c.fee ≤ c.debt 0 + c.march c.drain := by
  apply (Finset.sum_le_sum fun j hj => c.pay (c.ticks hj).1 (c.ticks hj).2).trans
  rw [Finset.sum_add_distrib]
  apply add_le_add _ le_rfl
  have e := c.telescope (fun a => -c.debt a)
  simp only [neg_sub_neg] at e
  apply le_trans e.le
  simp [debt,c.await_end,c.free,c.gone]


def error (i) :=
  c.hi i - (c.K i).lowerDepth t.q c.W +
    c.ν i * (c.m + c.d + (c.K i).age * logPrime t.p)

def prize :=
  charge (t.S c.I 0) c.root +
    ∑ i, (c.ν i * (c.loudPay i - c.softPay i) + c.error i * rk (c.V i))

lemma bound : c.march c.fee ≤ c.prize := by
  have d0 : c.march c.drain ≤ ∑ i, c.ν i * (c.loudPay i + (c.m+c.d)*rk (c.V i)) := by
    unfold march drain
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (c.ladder i) (c.K i).band.lower_pos.le
  calc
    _ ≤ _ := c.paid
    _ ≤ charge (t.S c.I 0) c.root + (∑ i, c.hi i*rk (c.V i)) -
        (∑ i, c.basePay i) - (∑ i, (c.K i).lowerDepth t.q c.W*rk (c.V i)) +
        ∑ i, c.ν i * (c.loudPay i + (c.m+c.d)*rk (c.V i)) := by
          simp only [debt,c.await_base,c.weight_initial]
          linarith only [d0,c.beginLot.2,c.credit_all]
    _ = c.prize := by
      rw [add_sub_assoc,add_sub_assoc,add_assoc,
          ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,prize]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold basePay error
      ring

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
