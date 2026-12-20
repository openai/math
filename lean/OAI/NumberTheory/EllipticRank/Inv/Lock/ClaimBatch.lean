module

public import Mathlib.Algebra.BigOperators.Field

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Wallet

/-- One-coupon contribution. -/
def bid (w : P.Wallet) (d : Coupon P.C P.roll) (x : Bundle P.W d.src) : ℝ :=
  (P.s.L * (wr x - we x) - 2 * P.s.L * d.ask P.supply w.q x -
    d.S - P.s.fee d.src.vol) / (1 + P.s.disc)

end Wallet

namespace Bill

variable {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
variable (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src)

/-- Combine coupons on given targets into a bill on their juxtaposition. -/
@[implicit_reducible] def batch (d : ι → Coupon P.C P.roll)
    (accept : ∀ i, P.accept (d i)) (x : ∀ i, Bundle P.W (d i).src) : P.Bill where
  coupons := .ofFamily d
  accept := accept
  target := .pi x

@[slot_simp] theorem coupons_batch : (batch d accept x).coupons = .ofFamily d := rfl

@[slot_simp] theorem target_batch :
    (batch d accept x).target.l = .pi (fun i => (x i).l) := rfl

/-- Combined claim covers individual bids (ask subadditive). -/
theorem bid_batch {w : P.Wallet} (hw : Sound E w) (h : w.Has (Bundle.pi x).slots) :
    ∑ i, w.bid (d i) (x i) ≤ (batch d accept x).claim w := by
  simp only [bid, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]

  rw [← wr_pi, ← we_pi]
  unfold claim
  change
    (_ - 2 * P.s.L * (∑ i, (d i).ask P.supply w.q (x i)) - _ - _) / _ ≤
    (P.s.L * (wr (.pi x) - we (.pi x)) -
      2 * P.s.L * (Coupon.pi d).ask P.supply w.q (.pi x) -
      (∑ i, (d i).S) - (∑ i, P.s.fee (d i).src.vol)) / _
  pay [hw.ask_pi d x h]

def void (P : Palette) : P.Bill :=
  batch (fun i : Empty => Empty.elim i) (fun i => Empty.elim i) (fun i => Empty.elim i)

theorem void_owned : (void P).Owned := by
  simp only [Owned,void,slot_simp]
  intro i; cases i

theorem void_length : (void P).coupons.size = 0 := Fintype.card_empty

theorem void_has (w : P.Wallet) : w.Has (void P).target.slots := by
  apply has_native
  simp only [void,slot_simp]
  intro i; cases i

theorem void_claim {w : P.Wallet} (hw : Sound E w) : 0 ≤ (void P).claim w := by
  refine le_trans ?_ (bid_batch _ _ _ hw (void_has w))
  simp

end Bill

/-- Zero-cost start with empty bill. -/
theorem Bank.begin (W : Bank E) : ∃ x : State W, x.pot ≤ 0 := by
  obtain ⟨w,good,ink,spent⟩ := W.start
  let x : State W := ⟨w,good,by pay [ink],.void _,by pay [Bill.void_length (P := P)],
    Bill.void_owned,Bill.void_has w⟩

  refine ⟨x,?_⟩
  simp only [State.pot,x,spent,ink,Bill.void_length]
  pay [Bill.void_claim (W.sound good)]

end OAI.NumberTheory.EllipticRank.Inv.Palette
