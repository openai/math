module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Face
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Piece
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

/-- Sale or padding token (use dummy coupon). -/
abbrev LotItem (B : P.Book) := B.Sale ⊕ P.C.Tok

@[implicit_reducible] def coupon : LotItem B → Coupon P.C P.roll
  | .inl j => j.d
  | .inr t => .pad _ _ t.shape

/-- Coupon input. -/
@[implicit_reducible] def take : (j : LotItem B) → Bundle P.C.tokens (coupon j).src
  | .inl j => j.x
  | .inr t => .single P.C.tokens t

variable (s) (r : B.Play) (k : ℕ) (pad : SlotList P.C.Tok)

/-- k copies of sales, padding tokens. -/
abbrev manifest := SlotList.deck k r.sale pad

theorem take_bag :
    (Bundle.pi fun i => take ((manifest r k pad).slot i)).l.bag =
      k • r.lots + pad.bag := by
  have g : pad.total (fun t => (take (B := B) (.inr t)).l.bag) = pad.bag := by
    simp only [take,slot_simp]; rfl
  rw [Bundle.l_pi,SlotList.bag_pi]
  exact (SlotList.total_deck k r.sale pad (fun j => (take j).l.bag)).trans (by
    rw [g,Book.Play.lots,SlotList.bag_pi]; rfl)

theorem coupons (on : B.On pad.bag) :
    (manifest r k pad).All fun j => P.accept (coupon j) :=
  SlotList.all_deck _ _ _ _ (fun i => (r.sale.slot i).accept) (fun i =>
    P.pads _ ((show B.Visible (pad.slot i) from .inl (on _ (pad.slot_mem i))).good.vol))

variable (on : B.On pad.bag)

/-- Their joint bill at reference targets. -/
@[implicit_reducible] def redeem (on : B.On pad.bag) : P.Bill :=
  Bill.batch (fun i => coupon ((manifest r k pad).slot i)) (coupons r k pad on)
    (fun i => s.mask.portfolio (take ((manifest r k pad).slot i)))

theorem redeem_rep :
    s.mask.Represents (s.redeem r k pad on).target (k • r.lots + pad.bag) := by
  rw [← take_bag]
  exact s.mask.represents (Bundle.pi fun i => take ((manifest r k pad).slot i))

theorem redeem_size (hi : k ≤ P.s.T^30) (size : pad.size ≤ P.s.T^40) :
    (s.redeem r k pad on).coupons.size ≤ P.s.T^50 := by
  change (manifest r k pad).size ≤ _
  rw [manifest,SlotList.size_deck]
  pay (products := 2) [hi,size,r.sale_size]

/-- Individual reference face value. -/
def appraisal (x : State W) (j : LotItem B) :=
  x.w.face (coupon j) (s.mask.portfolio (take j))

variable {s}

theorem Near.appraise (n : s.Near x) {t} (h : B.Visible t) :
    -(1 / (P.s.T : ℝ)^400) ≤ s.appraisal x (.inr t) := by
  refine le_trans ?_ (x.sound.face_pad (s.port t) (n.ready.port h))
  pay [s.we_port t,n.ready.err h]

theorem Near.appraise_all (n : s.Near x) (on : B.On pad.bag) :
    k * s.proceeds r x + pad.size * -(1 / (P.s.T : ℝ)^400) ≤
      (manifest r k pad).total (s.appraisal x) := by
  rw [manifest,SlotList.total_deck,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul,← SlotList.total_const]
  exact SlotList.total_le (fun i => n.appraise (.inl (on _ (pad.slot_mem i))))

/-- Bill targeting full reference cargo, claim covering predicted proceeds up to small costs. -/
theorem Near.redeem (n : s.Near x) (hi : k ≤ P.s.T^30)
    {c} (due : k • r.lots ≤ c) (active : B.On c) (size : c.card ≤ P.s.T^40) :
    ∃ b : P.Bill, s.mask.Represents b.target c ∧ b.coupons.size ≤ P.s.T^50 ∧
      k * s.proceeds r x ≤ b.claim x.w + volume c / (P.s.G : ℝ)^64 + 1 := by
  obtain ⟨z,rfl⟩ := exists_add_of_le due
  obtain ⟨l,rfl⟩ := SlotList.bag_onto z
  have on := active.sub le_add_self
  have small : l.size ≤ P.s.T^40 :=
    l.card_bag.symm.trans_le ((Multiset.card_le_card le_add_self).trans size)
  let b := s.redeem r k l on
  have rep : s.mask.Represents b.target _ := s.redeem_rep r k l on
  have len : b.coupons.size ≤ _ := s.redeem_size r k l on hi small
  have price : (manifest r k l).total (s.appraisal x) ≤ b.claim x.w +
      (b.coupons.size * P.s.dust + b.ticket.src.vol / (P.s.G : ℝ)^64) :=
    x.sound.batch _ (coupons r k l on) _ ((s.frame rep active size).has n)
  rw [rep.vol] at price
  exact ⟨b,rep,len,by pay [price,len,n.appraise_all r k l on,small]⟩

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette
