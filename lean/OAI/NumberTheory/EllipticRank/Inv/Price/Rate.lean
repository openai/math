module

public import OAI.NumberTheory.EllipticRank.Inv.API.WalletSlots
public import OAI.NumberTheory.EllipticRank.Inv.Pay

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

variable {α β : Shape P.g} {ι : Type} [Fintype ι]

theorem werr_nn (s : P.W.Slot) : 0 ≤ werr s := by
  cases s with
  | key k => exact k.stamp.nn
  | aux _ => change 0 ≤ P.s.dust; pay

theorem toll_nn (s : P.W.Slot) : 0 ≤ toll s := by
  cases s with
  | key k =>
    rw [toll]
    cases k.stamp.source
    · exact le_rfl
    · exact P.cost_nn _
  | aux _ => exact P.cost_nn _

theorem toll_le (s : P.W.Slot) : toll s ≤ (P.s.M : ℝ)^4 := by
  cases s with
  | key k =>
    rw [toll]
    cases k.stamp.source
    · change 0 ≤ (P.s.M : ℝ)^4; pay
    · exact P.cost_le _
  | aux _ => exact P.cost_le _

theorem Lot.bill_nn (x : P.Lot) : 0 ≤ x.bill :=
  SlotList.total_nn fun _ => toll_nn _

theorem Lot.bill_le (x : P.Lot) : x.bill ≤ x.size * (P.s.M : ℝ)^4 :=
  SlotList.total_bound fun _ => toll_le _

theorem we_nn (x : Bundle P.W α) : 0 ≤ we x :=
  SlotList.total_nn fun _ => werr_nn _

@[simp] theorem wr_turn (x : Bundle P.W α) (e : α.Iso β) :
    wr (x.turn e) = wr x := rfl

@[simp] theorem wr_single (k : P.Port) :
    wr (.single P.W k) = k.stamp.rate := by
  simp only [wr,slot_simp]; rfl

@[simp] theorem wr_one (s : P.Stamp) (α : Shape P.g) : wr (s.one α) = s.rate :=
  wr_single _

@[simp] theorem wr_prod (x : Bundle P.W α) (y : Bundle P.W β) :
    wr (x.prod y) = wr x + wr y := by
  simp only [wr,slot_simp]

@[simp] theorem wr_pi {X : ι → Shape P.g} (x : ∀ i, Bundle P.W (X i)) :
    wr (.pi x) = ∑ i, wr (x i) := by
  simp only [wr,slot_simp]

@[simp] theorem wr_nil (P : Palette) : wr (.nil P.W) = 0 := by
  simp only [wr,slot_simp]

@[simp] theorem we_turn (x : Bundle P.W α) (e : α.Iso β) :
    we (x.turn e) = we x := rfl

@[simp] theorem we_single (k : P.Port) :
    we (.single P.W k) = k.stamp.err := by
  simp only [we,slot_simp]; rfl

@[simp] theorem we_one (s : P.Stamp) (α : Shape P.g) : we (s.one α) = s.err :=
  we_single _

@[simp] theorem we_prod (x : Bundle P.W α) (y : Bundle P.W β) :
    we (x.prod y) = we x + we y := by
  simp only [we,slot_simp]

@[simp] theorem we_pi {X : ι → Shape P.g} (x : ∀ i, Bundle P.W (X i)) :
    we (.pi x) = ∑ i, we (x i) := by
  simp only [we,slot_simp]

@[simp] theorem we_nil (P : Palette) : we (.nil P.W) = 0 := by
  simp only [we,slot_simp]

end OAI.NumberTheory.EllipticRank.Inv.Palette
