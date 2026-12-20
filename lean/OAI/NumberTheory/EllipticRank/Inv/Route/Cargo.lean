module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Play

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable (P) in abbrev Cargo := Multiset P.C.Tok

def volume : P.Cargo →+ ℝ := dot fun t => t.shape.vol

theorem volume_mono : Monotone (volume (P := P)) :=
  dot_mono fun t => t.shape.vol_nonneg

theorem volume_nn (a : P.Cargo) : 0 ≤ volume a :=
  dot_nn fun t _ => t.shape.vol_nonneg

theorem volume_bundle {α} (a : Bundle P.C.tokens α) :
    volume a.l.bag = α.vol :=
  (dot_bag ..).trans a.vol.symm

theorem Trade.volume (t : P.Trade) : volume t.input.bag = t.vol :=
  dot_bag ..

namespace Book

/-- Supported on cabinet tokens. -/
def On (B : P.Book) (a : P.Cargo) : Prop :=
  ∀ t ∈ a, t ∈ B.tokens

variable {B : P.Book} {a b : P.Cargo}

theorem On.sub (h : B.On b) (e : a ≤ b) : B.On a :=
  fun _ m => h _ (Multiset.mem_of_le e m)

theorem On.add (h : B.On a) (g : B.On b) : B.On (a+b) :=
  fun t m => (Multiset.mem_add.mp m).elim (h t) (g t)

theorem on_zero : B.On 0 := by simp [On]

theorem On.copies (h : B.On a) (n : ℕ) : B.On (n • a) := by
  induction n with
  | zero => rw [zero_smul]; exact on_zero
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem on_bag {l} : B.On (SlotList.bag l) ↔ l.All (· ∈ B.tokens) :=
  (l.all_bag _).symm

theorem Job.out_vol {fast} (j : B.Job fast) :
    volume j.trade.output.bag = volume j.trade.input.bag := by
  cases j with
  | reset x y => exact (volume_bundle y).trans (volume_bundle x).symm
  | split f =>
    change volume ((SlotList.single f.k).prod (.single f.i)).bag = volume f.src.bag
    simp only [volume,dot_bag,SlotList.total_prod,SlotList.total_single]
    exact f.vol.symm.trans (SlotList.vol_bundle _ _)

namespace Play

variable (r : B.Play)

/-- Input cargo for a job pool. -/
def load (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.input).bag

/-- Output cargo for a job pool. -/
def unload (fast : Bool) : P.Cargo :=
  (SlotList.pi fun i => ((r.job fast).slot i).trade.output).bag

/-- Cargo for redemption pool. -/
def lots : P.Cargo :=
  (SlotList.pi fun i => (r.sale.slot i).trade.input).bag

/-- All inputs for one basket. -/
def demand : P.Cargo := r.load false + r.load true + r.lots

theorem load_on (f) : B.On (r.load f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem unload_on (f) : B.On (r.unload f) :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.output (Subtype.property _))

theorem lots_on : B.On r.lots :=
  on_bag.mpr ((SlotList.all_pi ..).mpr fun _ => B.input (Subtype.property _))

theorem demand_on : B.On r.demand :=
  ((r.load_on _).add (r.load_on _)).add r.lots_on

private theorem bound {α : Type*} (l : SlotList α) (sz : l.size ≤ 2 * P.s.T)
    (f : α → SlotList P.C.Tok) (h : ∀ i, (f i).size ≤ P.s.M) :
    (SlotList.pi fun i => f (l.slot i)).bag.card ≤ P.s.T^2 := by
  rw [SlotList.card_bag,SlotList.size_pi]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h (l.slot i))).trans ?_
  rw [Finset.card_univ,smul_eq_mul]
  change l.size * _ ≤ _
  pay [sz]

theorem load_card (f) : (r.load f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem unload_card (f) : (r.unload f).card ≤ P.s.T^2 :=
  bound _ (r.job_size f) (fun j => j.trade.output) (fun j => j.trade.out_good.1)

theorem lots_card : r.lots.card ≤ P.s.T^2 :=
  bound _ r.sale_size (fun j => j.trade.input) (fun j => j.trade.in_good.1)

theorem demand_card : r.demand.card ≤ P.s.T^3 := by
  rw [demand,Multiset.card_add,Multiset.card_add]
  pay [r.load_card false,r.load_card true,r.lots_card]

theorem dot_demand (h : P.Heights) :
    dot h r.demand = r.total (fun t => t.input.total h) := by
  simp only [demand,map_add,load,lots,dot_bag,SlotList.total_pi]
  exact (r.breakdown fun t => t.input.total h).symm

theorem demand_vol : volume r.demand ≤ r.bulk :=
  (r.dot_demand _).trans_le r.vol_le

theorem unload_eq (f) : volume (r.unload f) = volume (r.load f) := by
  rw [load,unload,SlotList.bag_pi,SlotList.bag_pi,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun _ _ => Job.out_vol _)

theorem unloads : volume (r.unload false + r.unload true) ≤ r.bulk := by
  rw [map_add,unload_eq,unload_eq,← map_add]
  exact (volume_mono (a := _) (b := r.demand) le_self_add).trans r.demand_vol

/-- Debit via demand and discounted unloads. -/
theorem debts_eq (h : P.Heights) :
    r.debts h = dot h r.demand - (dot h (r.unload false) + (1-P.s.disc) * dot h (r.unload true)) := by
  rw [debts]; unfold Trade.debt Basket.total
  rw [dot_sub,dot_demand]
  refine congrArg (_ - ·) ?_
  rw [r.dot_pools]
  have jobs (f) : (r.job f).total (fun j => j.trade.payout * j.trade.output.total h) =
      (if f then 1-P.s.disc else 1) * dot h (r.unload f) := by
    rw [unload,dot_bag,SlotList.total_pi,Finset.mul_sum]
    have key (f) (j : B.Job f) : j.trade.payout = (if f then 1-P.s.disc else 1) := by
      cases f <;> cases j <;> rfl
    exact Finset.sum_congr rfl (fun i _ => congrArg (· * _) (key f _))
  have sold : r.sale.total (fun j => j.trade.payout * j.trade.output.total h) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    change 1 * (SlotList.nil _).total h = 0
    rw [SlotList.total_nil,mul_zero]
  rw [jobs,jobs,sold]
  simp

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette
