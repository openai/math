module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.ClaimBatch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace Bill
variable {ι : Type} [Fintype ι] (b : ι → P.Bill)

/-- Merge into one flat bill on the combined targets. -/
@[implicit_reducible] def file : P.Bill where
  coupons := .pi fun j => (b j).coupons
  accept := (SlotList.all_pi ..).mpr (fun j => (b j).accept)
  target := (Bundle.pi fun j => (b j).target).turn {
    toFun u k := u k.1 k.2
    invFun v j k := v ⟨j,k⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem file_length : (file b).coupons.size = ∑ j, (b j).coupons.size :=
  SlotList.size_pi _

theorem file_S :
    (file b).ticket.S = ∑ j, (b j).ticket.S :=
  SlotList.total_pi (fun j => (b j).coupons) Coupon.S

theorem file_fee : (file b).fee = ∑ j, (b j).fee :=
  SlotList.total_pi ..

/-- Flat and nested coupon noise contexts reindex. -/
@[implicit_reducible] def fileNoise :
    (file b).ticket.noise.ctx.Reindex
      (Coupon.pi fun j => (b j).ticket).noise.ctx where
  a := {
    toFun u := ⟨u.1.1,⟨u.1.2,u.2⟩⟩
    invFun v := ⟨⟨v.1,v.2.1⟩,v.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  b := {
    toFun u t j k := u t ⟨j,k⟩
    invFun v t i := v t i.1 i.2
    left_inv _ := rfl
    right_inv _ := rfl }
  ha _ := rfl
  hb _ _ := rfl

theorem file_saw (t) :
    ((file b).ticket.saw P.supply (file b).target t).Same
      ((Coupon.pi fun j => (b j).ticket).saw P.supply (.pi fun j => (b j).target) t) := by
  let r : (file b).target.ctx.Reindex (Bundle.pi fun j => (b j).target).ctx :=
    Bundle.turnView ..
  refine Block.Same.tap (r.prod ((fileNoise b).map P.supply)) 1 ((file b).ticket.see t)
    ((Coupon.pi fun j => (b j).ticket).see t) ?_
  intro u v
  exact ⟨fun h => funext fun x => funext fun j => funext fun k => congrFun (congrFun h x) ⟨j,k⟩,
    fun h => funext fun x => funext fun k => congrFun (congrFun (congrFun h x) k.1) k.2⟩

variable {w : P.Wallet}

theorem file_ask (hw : Sound E w) (has : w.Has (file b).target.slots) :
    (file b).ticket.ask P.supply w.q (file b).target ≤
      ∑ j, (b j).ticket.ask P.supply w.q (b j).target := by
  refine le_trans ?_ (hw.ask_pi _ _ has)
  rw [Coupon.ask_eq,Coupon.ask_eq]
  exact (Finset.expect_congr rfl (fun t _ => (file_saw b t).cost hw.invariant)).le

/-- Claim superadditive on merging by ask subadditivity. -/
theorem file_claim (hw : Sound E w) (has : w.Has (file b).target.slots) :
    ∑ j, (b j).claim w ≤ (file b).claim w := by
  unfold claim
  rw [file_S]
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.mul_sum]
  have r : wr (file b).target = ∑ j, wr (b j).target := wr_pi _
  have e : we (file b).target = ∑ j, we (b j).target := we_pi _
  rw [file_fee,r,e]
  pay [file_ask b hw has]

/-- Merge two bills. -/
@[implicit_reducible] def fuse (c d : P.Bill) : P.Bill :=
  file fun j : Bool => if j then c else d

theorem fuse_length (c d : P.Bill) :
    (c.fuse d).coupons.size = c.coupons.size + d.coupons.size := by
  simp [fuse,file_length]

theorem Owned.fuse {c d : P.Bill} (a : c.Owned) (b : d.Owned) :
    (c.fuse d).Owned := by
  rintro ⟨(_|_),j⟩
  · exact b j
  · exact a j

theorem fuse_has {c d : P.Bill} (h : w.Has (c.target.slots.prod d.target.slots)) :
    w.Has (c.fuse d).target.slots := by
  apply h.of_bag
  change (SlotList.pi fun j : Bool => (if j then c else d).target.slots).bag = _
  rw [SlotList.bag_pi,SlotList.bag_prod,Fintype.sum_bool]; rfl

theorem fuse_claim (c d : P.Bill) (hw : Sound E w)
    (h : w.Has (c.target.slots.prod d.target.slots)) :
    c.claim w + d.claim w ≤ (c.fuse d).claim w :=
  le_trans (by rw [Fintype.sum_bool]; exact le_rfl) (file_claim _ hw (fuse_has h))

end Bill

/-- Add bill to dormant bill: potential drops by at least added claim less length charge. -/
theorem State.Safe.file {x : State W} (h : x.Safe) (c : P.Bill) (owner : c.Owned)
    (has : x.w.Has (c.target.slots.prod x.bill.target.slots))
    (size : (c.coupons.size : ℝ) ≤ P.s.H / 2) :
    ∃ y : State W, y.w = x.w ∧
      y.pot ≤ x.pot - c.claim x.w + c.coupons.size / (P.s.T : ℝ)^300 := by
  refine ⟨⟨x.w,x.good,x.ink,c.fuse x.bill,
    by rw [Bill.fuse_length]; pay [h.length,size],owner.fuse x.owned,Bill.fuse_has has⟩,rfl,?_⟩
  simp only [State.pot,Bill.fuse_length]
  pay [c.fuse_claim _ x.sound has]

end OAI.NumberTheory.EllipticRank.Inv.Palette
