module

public import OAI.NumberTheory.EllipticRank.Inv.Book
public import OAI.NumberTheory.EllipticRank.Inv.API.Dot

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

namespace Book
variable {B : P.Book}

abbrev Tx (B : P.Book) := ↥B.trades

variable (B)

/-- Split/reset trades in two pools (slow/fast).
Fast jobs are discounted splits (earning rebate). -/
inductive Job : Bool → Type 1
  | reset {α : Shape P.g} (x y : Bundle P.C.tokens α)
      {hx : P.GoodLot x.l} {hy : P.GoodLot y.l}
      (mem : Trade.reset x y hx hy ∈ B.trades) : Job false
  | split (f : P.C.Fork) {good : P.GoodFork f} {fast : Bool}
      (mem : Trade.split f good fast ∈ B.trades) : Job fast

/-- Cash trade in book. -/
structure Sale where
  d : Coupon P.C P.roll
  accept : P.accept d
  x : Bundle P.C.tokens d.src
  good : P.GoodLot x.l
  mem : Trade.cash d accept x good ∈ B.trades

/-- Basket of trades from book: two job pools and sales. -/
structure Basket where
  job (fast : Bool) : SlotList (B.Job fast)
  sale : SlotList B.Sale

variable {B} {fast : Bool}

def Job.tx : B.Job fast → B.Tx
  | .reset _ _ m => ⟨_,m⟩
  | .split _ m => ⟨_,m⟩

def Sale.tx (s : B.Sale) : B.Tx := ⟨_,s.mem⟩

@[implicit_reducible] def Job.fork : B.Job true → P.C.Fork
  | .split f _ => f

abbrev Job.trade (j : B.Job fast) := j.tx.val
abbrev Sale.trade (s : B.Sale) := s.tx.val

namespace Basket

/-- Combined multiset of trades. -/
def pools (r : B.Basket) : Multiset B.Tx :=
  (r.job false).bag.map Job.tx + (r.job true).bag.map Job.tx + r.sale.bag.map Sale.tx

theorem dot_pools {A : Type*} [AddCommMonoid A] (r : B.Basket) (f : B.Tx → A) :
    dot f r.pools = (r.job false).total (fun j => f j.tx) +
      (r.job true).total (fun j => f j.tx) + r.sale.total (fun s => f s.tx) := by
  simp only [pools,map_add,dot_map,dot_bag]

/-- Any multiset of trades in book can be organized into such a basket. -/
theorem partition (b : Multiset B.Tx) : ∃ r : B.Basket, r.pools = b := by
  suffices ∃ (s : Multiset (B.Job false)) (f : Multiset (B.Job true)) (c : Multiset B.Sale),
      s.map Job.tx + f.map Job.tx + c.map Sale.tx = b by
    obtain ⟨s,f,c,e⟩ := this
    obtain ⟨s,rfl⟩ := SlotList.bag_onto s
    obtain ⟨f,rfl⟩ := SlotList.bag_onto f
    obtain ⟨c,rfl⟩ := SlotList.bag_onto c
    exact ⟨⟨fun | false => s | true => f, c⟩,e⟩
  induction b using Multiset.induction with
  | empty => exact ⟨0,0,0,by simp⟩
  | cons t b ih =>
    obtain ⟨s,f,c,rfl⟩ := ih
    obtain ⟨t,m⟩ := t
    cases t with
    | reset x y =>
      exact ⟨.reset x y m ::ₘ s, f, c, by simp; rfl⟩
    | split g _ fast =>
      cases fast
      · exact ⟨.split g m ::ₘ s, f, c, by simp; rfl⟩
      · exact ⟨s, .split g m ::ₘ f, c, by simp; rfl⟩
    | «cash» d a x h =>
      exact ⟨s,f,⟨d,a,x,h,m⟩ ::ₘ c, by simp; rfl⟩

variable (r : B.Basket)

/-- Number of trades. -/
def count := r.pools.card

theorem count_eq :
    r.count = (r.job false).size + (r.job true).size + r.sale.size := by
  simp [count,pools,slot_simp]

theorem count_job (f) : (r.job f).size ≤ r.count := by
  rw [count_eq]; cases f <;> omega

theorem count_sale : r.sale.size ≤ r.count := by
  rw [count_eq]; omega

/-- Sum over trades. -/
def total {A : Type*} [AddCommMonoid A] (f : P.Trade → A) : A :=
  dot (fun t : B.Tx => f t.val) r.pools

theorem breakdown {A : Type*} [AddCommMonoid A] (f : P.Trade → A) :
    r.total f = (r.job false).total (fun j => f j.trade) +
      (r.job true).total (fun j => f j.trade) + r.sale.total (fun s => f s.trade) :=
  r.dot_pools _

/-- Margin scale.
Total input volume plus count/M (also handles volume zero). -/
def bulk := r.total Trade.vol + r.count / (P.s.M : ℝ)

end Basket
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
