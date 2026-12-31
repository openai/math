module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert.Glow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree

/-! Cost of moving the slot from width zero to width W. Use a single twist
and account for differing excesses on subbands. -/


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

abbrev hi (i) := (c.K i).upperDepth t.q c.W

lemma forward (K) :
    (t.S K 0).Budget (t.S K c.W) (t.openSlot K c.W)
      ((B.prime t.q).twist (K.upperDepth t.q c.W)) := by
  have d := t.law.damped K t.hq le_rfl c.pw
  rw [sub_zero] at d
  obtain ⟨g,_,e,u⟩ := d.up
  rwa [(t.la K le_rfl c.pw).monic.cancel.mp ((t.closed K c.pw).trans e.symm)]

abbrev lobby := c.stage.twist ((B.prime t.q).twist c.maxD)

lemma ticket (i) :
    (t.S (c.K i) 0).Budget c.lobby (c.bus 0 i ≫ₐ t.openSlot c.I c.W)
      ((B.prime t.q).twist (-(c.maxD-c.hi i))) := by
  rw [t.access_res c.chords (c.sub i) c.pw, Bundle.budget_twist_right]

  rw [←Place.twist_add,neg_sub,sub_add_cancel]
  simpa only [add_zero] using (c.forward _).seq ((t.S _ _).integral_map c.stage (t.res ..)).budget

abbrev salon : Span B := ⟨t.q,0,c.maxD⟩

lemma checkin (f : Mor (t.S c.I 0).obj c.lobby.obj)
    (e : (t.S c.I 0).map c.lobby f = t.openSlot c.I c.W) :
    (∑ i, (c.maxD-c.hi i)*rk (c.V i)) ≤
      charge (t.S c.I 0) c.root - charge c.lobby c.all := by
  let A := t.S c.I 0
  let t' : Till A := ⟨c.lobby,f,⊥⟩
  have n : t'.next c.root = ⊥ := by
    change _ ⊓ ((t.S c.I 0).map c.lobby f).pull ⊥ = _
    rw [e,Mor.pull_bot,(t.access c.I c.pw).monic.ker,inf_bot_eq]
  have o : t'.out c.root = c.all := by
    change ((t.S c.I 0).map c.lobby f).push _ ⊔ ⊥ = _
    rw [sup_bot_eq,e]
  have a := t'.claim_one c.rat c.lobby.rational_bot c.salon
  rw [Till.loss,Till.cash,n,o,charge_bot,charge_bot A,
      add_zero,sub_zero,c.salon.bot,rk_bot,sub_zero] at a
  apply le_trans _ a
  let U i := c.salon.chunk (t.S (c.K i) 0) (c.maxD-c.hi i) (c.V i)
  have p := c.split c.salon t.hq c.maxD_pos le_rfl
  have k (i) : c.salon.Fits (c.maxD-c.hi i) := by

    exact ⟨sub_nonneg.mpr (c.within i),sub_le_self _ (mul_nonneg
      (add_nonneg c.pw (mul_nonneg (c.K i).pos.le (logPrime_pos _).le))
      (c.K i).band.upper_pos.le)⟩
  have r : rk (mix (c.mic c.salon 0) U) = ∑ i, (c.maxD-c.hi i)*rk (c.V i) := by
    rw [p.size]
    exact Finset.sum_congr rfl fun i _ => (c.salon.strip_size (k i) _ _).trans
      (by rw [show c.salon.a=0 from rfl,sub_zero])
  rw [←r]
  apply rk_mono
  refine mix_le _ fun i => le_inf ?_ ?_
  · apply (Mor.push_mono _ ((c.salon.strip (k i) _ _).le.trans inf_le_left)).trans
    exact c.salon.move (le_mix (c.bus 0) c.V i)
  · rw [Till.toll,←Mor.push_le_iff,←Mor.seq_push,mic,←AF.map_seq]
    apply chunk_push _ _ (k i)
    let s := c.salon.thru (c.maxD-c.hi i)
    have h : s.red.map (t.res c.I (c.K i) 0 ≫ₐ t'.f) = 0 := by
      apply shutoff (D:=c.lobby) s _ (k i).1 (k i).1 (sub_zero _).le
      rw [Bundle.map_seq,e]
      exact c.ticket i
    rw [h,Mor.zero_push]
    exact bot_le


lemma beginLot :
    c.stage.Rational c.all ∧
    charge c.stage c.all ≤ charge (t.S c.I 0) c.root + ∑ i, c.hi i * rk (c.V i) := by
  obtain ⟨f,e⟩ := c.forward c.I
  have a : c.lobby.Rational c.all := by
    rw [all,onstage,←e]
    exact c.rat.push _ f
  have r := (c.stage.rational_twist _ c.all).mp a
  refine ⟨r,?_⟩
  have h := c.checkin f e
  rw [charge_twist r,c.all_size] at h
  have d : ((B.prime t.q).twist c.maxD).deg = c.maxD := by simp [Venue.weight]
  simp only [d,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  linarith only [h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Concert
