module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Convex
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp
public import OAI.NumberTheory.EllipticRank.Inv.Game.Play
public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

/-- Pool error over places. -/
theorem weighted_bound {f : P.K.V → ℝ} {r : ℝ} (nn : 0 ≤ r) (h : ∀ v, |f v| ≤ r) :
    |∑ v, P.K.wt v * f v| ≤ P.s.l * r := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right P.wt_le nn))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (P.wt_nn _)]
  exact mul_le_mul_of_nonneg_left (h v) (P.wt_nn v)

namespace Blanket

variable {p : P.Table} (hp : P.Blanket p)
include hp

theorem ent (c : Ctx P.C.tokens.Sym) {X : Type} (f : c.Ω → X) :
    |p.ent c f| ≤ (P.s.M : ℝ)^20 :=
  (hp.bound none _ zero_le_one (c.clamp_tap 1 f zero_le_one le_rfl)).trans_eq (one_mul _)

theorem rkey (t : P.C.Tok) :
    |p.rkey t| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem rate {l} (h : P.GoodLot l) :
    |l.total p.rkey| ≤ (P.s.M : ℝ)^21 :=
  (abs_total_bound (fun _ => hp.rkey _)).trans (by pay [h.1])

theorem diff {α} (x y : Bundle P.C.tokens α) :
    |p.diff x y| ≤ (P.s.M : ℝ)^20 := hp.ent _ _

theorem ask (d : Coupon P.C P.roll) (x : Bundle P.C.tokens d.src) :
    |d.ask P.C.offer p x| ≤ (P.s.M : ℝ)^20 := by
  unfold Coupon.ask; exact abs_expect_bound (fun _ => hp.ent _ _)

theorem rebate {K I : Shape P.g} (x : Bundle P.C.tokens (K.prod I)) :
    |p.rebate P.s.B x| ≤ (P.s.M : ℝ)^24 := by
  unfold Db.rebate
  refine (weighted_bound (r := (P.s.M : ℝ)^22) (by pay) ?_).trans (by pay)
  intro v
  have h v := hp.bound v _ (d := P.s.M) (by pay)
    (x.clamp_proj 0 P.s.B (by pay) (by pay [P.s.B_le]))
  pay [h none,h (some v)]

theorem payoff (t : P.Trade) :
    |t.payoff p| ≤ (P.s.M : ℝ)^24 := by
  cases t with
  | reset x y hx hy =>
    rw [Trade.payoff]
    pay [hp.rate hx,hp.rate hy,hp.diff x y]
  | split f g earn =>
    cases earn
    · rw [Trade.payoff]; pay
    · exact hp.rebate _
  | «cash» d a x g =>
    rw [Trade.payoff]
    pay [hp.rate g,hp.ask d x,P.S_le a]

end Blanket

theorem Cap.bound {h : P.Heights} (cap : P.Cap h) {l} (g : P.GoodLot l) :
    l.total h ≤ (P.s.M : ℝ)^4 := by
  refine (SlotList.total_bound (r := (P.s.M : ℝ)^2) ?_).trans (by pay [g.1])
  intro i; exact (cap.le _).trans (by pay [(g.2 i).vol])

namespace Trade

/-- Excess payoff over debit and slack. -/
def excess (p : P.Table) (h : P.Heights) (t : P.Trade) :=
  t.payoff p - t.debt h - P.s.slack t.vol

theorem honest {p : P.Table} {h : P.Heights} {t : P.Trade} :
    t.Honest p h ↔ t.excess p h ≤ 0 := by
  unfold Honest excess debt; constructor <;> intro e <;> pay [e]

theorem payout_nn (t : P.Trade) : 0 ≤ t.payout := by
  unfold payout; split <;> pay

/-- Uniform lower bound lets us round frequencies upward. -/
theorem excess_low {p : P.Table} {h : P.Heights} (hp : P.Blanket p) (cap : P.Cap h)
    (t : P.Trade) :
    -((P.s.M : ℝ)^30) ≤ t.excess p h := by
  have pos : 0 ≤ t.payout * t.output.total h :=
    mul_nonneg (payout_nn _) (SlotList.total_nn (fun _ => cap.nn _))
  unfold excess debt
  pay [hp.payoff t,cap.bound t.in_good,pos,t.vol_le]

/-- Excess affine in prices and heights. -/
theorem excess_blend {p q : P.Table} {h k : P.Heights} (t : P.Trade) (m : Blend) :
    m.Mix (t.excess p h) (t.excess q k) (t.excess (m.of p q) (m.of h k)) :=
  Blend.sub (Blend.sub (t.payoff_blend m) (by unfold debt; price_blend)) (Blend.const _)

end Trade
end OAI.NumberTheory.EllipticRank.Inv.Palette
