module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

public import OAI.NumberTheory.EllipticRank.Inv.Lock.Geometry
public import OAI.NumberTheory.EllipticRank.Inv.Price.BatchAsk

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill

/-- Conservative claim amount. Discounting will leave slack to charge
discrepancy per fast execution step. -/
def claim (b : P.Bill) (w : P.Wallet) : ℝ :=
  (P.s.L * (wr b.target - we b.target) -
    2 * P.s.L * b.ticket.ask P.supply w.q b.target - b.ticket.S - b.fee) / (1 + P.s.disc)

theorem claim_mono {w w' : P.Wallet} (b : P.Bill)
    (le : b.ticket.ask P.supply w'.q b.target ≤ b.ticket.ask P.supply w.q b.target) :
    b.claim w ≤ b.claim w' := by unfold claim; pay [le]

/-- Bill uses only hero ports (separate availability check required). -/
def Owned (b : P.Bill) : Prop :=
  b.target.l.All (fun k => k.stamp.hero = true)

theorem Owned.held {b : P.Bill} (h : b.Owned) :
    b.target.l.All (fun k => ¬ k.Native) :=
  fun i n => by cases n.hero.symm.trans (h i)

theorem Owned.special {b : P.Bill} (h : b.Owned) :
    Special b.target.slots :=
  fun i => show (b.target.l.slot i).Native ∨ _ from Or.inr (h i)

end Bill

/-- Wallet with dormant bill. Bill targets are on hand and reserved.
Included bounds ensure cash conservation applies. -/
structure State (W : Bank E) where
  w : P.Wallet
  good : W.good w
  ink : w.ink ≤ P.s.H
  bill : P.Bill
  length : (bill.coupons.size : ℝ) ≤ P.s.H
  owned : bill.Owned
  has : w.Has bill.target.slots

namespace State

/-- Net spend less claim on dormant bill; plus a deterrent for long history
(lots of ink or coupons). -/
def pot (x : State W) : ℝ :=
  x.w.spent - x.bill.claim x.w +
  (x.w.ink + x.bill.coupons.size) / (P.s.T : ℝ) ^ 300

/-- y is in the forward ball of radius d about x: gap at most d
and potential also rises by at most d. No actual moves required. -/
structure Below (x : State W) (d : ℝ) (y : State W) : Prop where
  gap : x.w.Gap d y.w
  pot : y.pot ≤ x.pot + d

variable {x y z : State W} {d e : ℝ}

theorem below_refl (x : State W) : x.Below 0 x := ⟨x.w.gap_refl, by simp⟩

theorem Below.nn (h : x.Below d y) : 0 ≤ d := h.gap.nn

theorem Below.trans (h : x.Below d y) (g : y.Below e z) :
    x.Below (d+e) z :=
  ⟨h.gap.trans g.gap, by cash only [h.pot,g.pot]⟩

theorem Below.mono (h : x.Below d y) (le : d ≤ e) : x.Below e y :=
  ⟨h.gap.mono le, by cash only [h.pot,le]⟩

variable (x)

theorem sound : Sound E x.w := W.sound x.good

/-- Net spend covers dormant claim: cash conservation and nonnegativity of spend. -/
theorem covered : x.bill.claim x.w ≤ x.w.spent := by
  unfold Bill.claim
  pay [x.sound.cash _ x.length x.ink x.owned.held x.has,
    x.sound.spent, x.sound.full_range _ x.has]

theorem pot_low :
    x.w.ink + x.bill.coupons.size ≤ x.pot * (P.s.T : ℝ)^300 := by
  unfold pot; pay [x.covered]

theorem nn : 0 ≤ x.pot := by
  pay [x.pot_low, x.sound.ink]

/-- Potential moderate, so spare room for coupons and ink. -/
def Safe : Prop := x.pot ≤ (P.s.R : ℝ)^100

variable {x}

theorem Safe.ink (h : x.Safe) : x.w.ink ≤ P.s.H / 2 := by
  pay [h,x.pot_low] unfold [Safe]

theorem Safe.length (h : x.Safe) : (x.bill.coupons.size : ℝ) ≤ P.s.H / 2 := by
  pay [h,x.pot_low,x.sound.ink] unfold [Safe]

/-- Move on unreserved lot, keeping dormant bill. -/
structure Walk (x : State W) (l : P.Lot) (y : State W) : Prop where
  move : x.w.Move l y.w
  has : x.w.Has (l.prod x.bill.target.slots)
  bill : y.bill = x.bill

/-- Lift a move (with stock and space to spare) to the state geometry. -/
theorem Safe.walk (h : x.Safe) {l : P.Lot} {w' : P.Wallet} (good : W.good w')
    (mv : x.w.Move l w') (has : x.w.Has (l.prod x.bill.target.slots))
    (size : (l.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = w' ∧ x.Walk l y :=
  ⟨⟨w',good,by pay [h.ink,mv.ink,size],x.bill,x.length,x.owned,mv.survive has⟩,
    rfl,mv,has,rfl⟩

variable {l : P.Lot}

/-- Leaving dormant alone cannot decrease its value (cold ask does not increase). -/
theorem Walk.claim (h : x.Walk l y) :
    x.bill.claim x.w ≤ y.bill.claim y.w := by
  rw [h.bill]
  apply Bill.claim_mono
  rw [Coupon.ask_eq,Coupon.ask_eq]
  refine Finset.expect_le_expect fun t _ => h.move.cold _ ?_
  rw [Coupon.slots_saw]
  exact (h.has.fresh x.bill.ticket.noise.slots).of_bag (by simp only [SlotList.bag_prod,add_assoc])

theorem Walk.pot (h : x.Walk l y) :
    y.pot ≤ x.pot + (y.w.spent - x.w.spent) + l.size / (P.s.T : ℝ)^300 := by
  unfold State.pot
  pay [h.claim, h.move.ink, congrArg (fun (b : P.Bill) => b.coupons.size) h.bill]

theorem Walk.pot_bill (h : x.Walk l y) :
    y.pot ≤ x.pot + l.bill + l.size / (P.s.T : ℝ)^300 := by
  pay [h.pot,h.move.spent]

/-- Radius cost of a walk controlled by lot size. -/
theorem Walk.below (h : x.Walk l y)
    (le : l.size * (P.s.M : ℝ)^5 ≤ d) :
    x.Below d y :=
  ⟨(h.move.gap h.has.left).mono (by pay [le]),
    by pay [le,h.pot_bill,Lot.bill_le l]⟩

/-- Nearly minimize potential in a radius-zero ball; robust to further gap-zero transitions. -/
theorem mini (x : State W) :
    ∃ y, x.Below 0 y ∧ ∀ z : State W, y.w.Gap 0 z.w → y.pot ≤ z.pot + 1 := by
  let S : Set ℝ := {r | ∃ y, x.Below 0 y ∧ y.pot = r}
  have ne : S.Nonempty := ⟨_, x, x.below_refl, rfl⟩
  have bd : BddBelow S := ⟨0, by rintro _ ⟨y,-,rfl⟩; exact y.nn⟩

  obtain ⟨_,⟨y,h,rfl⟩,lo⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + 1 by cash only)
  refine ⟨y,h,fun z g => ?_⟩
  by_contra! bad
  have hz : z.pot ∈ S :=
    ⟨z,⟨h.gap.zero_trans g,by cash only [bad,h.pot]⟩,rfl⟩
  cash only [bad,lo,csInf_le bd hz]

end State

end OAI.NumberTheory.EllipticRank.Inv.Palette
