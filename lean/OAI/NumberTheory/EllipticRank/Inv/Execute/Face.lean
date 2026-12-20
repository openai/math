module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Proceeds
public import OAI.NumberTheory.EllipticRank.Inv.Execute.File
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Hold

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Wallet.Sound
variable {w : P.Wallet} (hw : Sound E w)
include hw

open scoped BigOperators

/-- Fair coin: padding ask equals half full entropy. -/
theorem ask_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    2 * (Coupon.pad P.C P.roll α).ask P.supply w.q b = w.q.full b := by
  let c := P.supply.ctx (Bundle.nil P.C).ctx
  have has : w.Has (b.slots.prod c.toSlotList) := h.fresh _
  suffices e : (Coupon.pad P.C P.roll α).ask P.supply w.q b =
      𝔼 t, if P.roll.bit t then w.q.full b else 0 by
    rw [e,P.roll.fair (fun f => if f then w.q.full b else 0)]
    simp
  refine Finset.expect_congr rfl (fun t _ => ?_)
  change w.q.ent (b.ctx.prod c)
    (fun u j => ((if P.roll.bit t then LinearMap.fst _ _ _ else 0) :
      (α.prod (.empty _)).Hom α) (u.1 j,u.2 j)) = _
  split
  · exact (hw.cold_same (Block.Same.tap_fst (c := b.ctx) 1 id c)).trans (hw.noop _ _ _ has)
  · exact (hw.cold_same (Block.Same.tap_noop (c := b.ctx.prod c)
      1 (fun _ => (0 : α.Label)) (fun _ _ => rfl))).trans
        ((hw.core _ has).zero none)

theorem face_pad {α} (b : Bundle P.W α) (h : w.Has b.slots) :
    -(2 * P.s.L * we b) ≤ w.face (.pad P.C P.roll α) b := by
  unfold Wallet.face
  rw [show (Coupon.pad P.C P.roll α).S = 0 from rfl]
  pay [hw.ask_pad b h,hw.full_range b h,we_nn b]

end Wallet.Sound

namespace Bill

variable {w : P.Wallet} (hw : Sound E w) (b : P.Bill)

/-- Change target but keep coupons. -/
@[implicit_reducible] def on (b : P.Bill) (a : Bundle P.W b.ticket.src) : P.Bill :=
  {b with target := a}

include hw in
/-- Replacing target loses at most weighted discrepancy in claim,
by ask substitution and the discount built into claims. -/
theorem recover (a : Bundle P.W b.ticket.src)
    (h : w.Has (a.slots.prod b.target.slots)) {i : ℕ} (hi : i ≤ P.s.l^2) :
    b.claim w ≤ (b.on a).claim w + P.weight i * w.delta a b.target := by
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (weight_low hi) (hw.delta_nn a _ h)))
  rw [claim,claim]
  change _ ≤ (P.s.L * (wr a - we a) -
    2 * P.s.L * b.ticket.ask P.supply w.q a - b.ticket.S - b.fee) / _ + _
  pay [hw.ask b.ticket a b.target h,we_nn a,we_nn b.target] unfold [delta]

end Bill

/-- Total face value at most joint claim plus fees. -/
theorem Wallet.Sound.batch {w : P.Wallet} (hw : Sound E w)
    {ι : Type} [Fintype ι] (d : ι → Coupon P.C P.roll)
    (ok : ∀ j, P.accept (d j)) (a : ∀ j, Bundle P.W (d j).src)
    (h : w.Has (Bundle.pi a).slots) :
    ∑ j, w.face (d j) (a j) ≤
      (Bill.batch d ok a).claim w + (Fintype.card ι * P.s.dust +
        (Coupon.pi d).src.vol / (P.s.G : ℝ)^64) := by
  refine le_trans ?_ (add_le_add (Bill.bid_batch d ok a hw h) le_rfl)
  have fee : ∑ j, P.s.fee (d j).src.vol =
      Fintype.card ι * P.s.dust + (Coupon.pi d).src.vol / (P.s.G : ℝ)^64 := by
    simp [Scale.fee,Shape.vol_pi,finsum_eq_sum_of_fintype,
      Finset.sum_add_distrib,← Finset.sum_div]
  rw [← fee,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  pay [(d j).src.vol_nonneg] unfold [Wallet.face,bid]

namespace Seal
variable {s : Seal W B} {x : State W}

/-- A claim on the reference portfolio certifies an equity lower bound.
Retarget to actual (all heroes), file as dormant (gap zero since same wallet),
use near-minimality of base potential. -/
theorem Near.collect (n : s.Near x) (gap : s.base.w.Gap 0 x.w)
    {c i q error must} (h : s.Holds x c i q error must)
    (few : i ≤ P.s.l^2) (heroes : must)
    (b : P.Bill) (f : s.Frame b.target)
    (rep : s.mask.Represents b.target c)
    (size : b.coupons.size ≤ P.s.T^50) :
    s.base.pot + b.claim x.w - 2 ≤ q := by
  obtain ⟨a,free,le,-,hero⟩ := h _ rep
  obtain ⟨y,e,pot⟩ := n.safe.file (b.on a) (hero heroes) free.has
    (by change (b.coupons.size : ℝ) ≤ _; pay [size])
  change y.pot ≤ x.pot - (b.on a).claim x.w + b.coupons.size / _ at pot
  have low := s.minimum (x := y) (by rwa [e])
  have nn : 0 ≤ a.slots.total toll := Lot.bill_nn _
  pay [b.recover x.sound a (free.available n f) few,pot,low,size,le,nn] unfold [State.equity]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
