module

public import OAI.NumberTheory.EllipticRank.Inv.Lock.State

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E}

namespace State.Safe

variable {x : State W} {d r : ℝ}

/-- Use bank peeling within a controlled radius. -/
theorem peel (sf : x.Safe) (A B : Cold P)
    (rich : x.w.Rich d (A.prod B).slots)
    (size : ((A.prod B).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H) :
    ∃ y, x.Below r y ∧ x.w.cold A + y.w.cold B ≤ x.w.cold (A.prod B) := by
  have le : (A.slots.size : ℝ) ≤ d := by
    rw [Block.slots_prod,SlotList.size_prod] at size
    pay [size]
  obtain ⟨w,good,mv,c⟩ := W.peel x.good A B (rich.has size)
  have has : x.w.Has (A.slots.prod x.bill.target.slots) :=
    ((rich.sub (by rw [Block.slots_prod,SlotList.bag_prod]; exact le_self_add)).combine
      x.has x.owned.special le).swap
  obtain ⟨y,rfl,h⟩ := sf.walk good mv has (by pay [le,room,low])
  exact ⟨y,h.below (by pay [le,room]),c⟩

/-- Componentwise lower prices valid throughout a ball sum to a lower price
at center. To lower bound an increment just peel the other blocks as one unit. -/
theorem peel_pi (sf : x.Safe) {ι : Type} [Fintype ι] (A : ι → Cold P)
    (rich : x.w.Rich d (Block.pi A).slots)
    (size : ((Block.pi A).slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (f : ι → ℝ)
    (price : ∀ i y, x.Below r y → f i ≤ y.w.cold (A i)) :
    ∑ i, f i ≤ x.w.cold (.pi A) := by
  refine le_trans ?_ (Block.sum_lower A _ f (fun _ _ => x.sound.cold_same) ?_)
  · rw [x.sound.cold_nil, zero_add]
  · intro i X h
    obtain ⟨y,b,c⟩ := sf.peel X (A i) (rich.sub h)
      ((Nat.cast_le.mpr (SlotList.size_mono h)).trans size) room low
    exact (add_le_add le_rfl (price i y b)).trans c

/-- In particular calmness controls two-copy loss. -/
theorem loss (sf : x.Safe) (A : Cold P)
    (rich : x.w.Rich d A.slots) {n : ℕ} (hn : 2 ≤ n)
    (size : n * (A.slots.size : ℝ) ≤ d)
    (room : d*(P.s.M : ℝ)^5 ≤ r) (low : r ≤ P.s.H)
    (price : ∀ y, x.Below r y → x.w.cold A ≤ y.w.cold A + (P.s.F : ℝ)⁻¹) :
    x.w.loss A n ≤ 2 / (P.s.F : ℝ) := by
  have step (m : ℕ) (hm : m+1 ≤ n) :
      x.w.cold (A.copies m) + x.w.cold A ≤
        x.w.cold (A.copies (m+1)) + (P.s.F : ℝ)⁻¹ := by
    obtain ⟨y,b,c⟩ := sf.peel (A.copies m) A ((rich_pi (fun _ => rich)).prod rich) (by
      simp only [slot_simp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      pay (products := 2) [hm,size]) room low
    have e : ((A.copies m).prod A).Same (A.copies (m+1)) :=
      Block.pile_eq.mp (by simp [Block.copies,add_nsmul])

    rw [x.sound.cold_same e] at c
    pay [price y b,c]
  unfold Wallet.loss
  have a := step (n-2) (by omega)
  have b := step (n-2+1) (by omega)
  rw [show n-2+1+1 = n by omega] at b
  exact max_le (by pay) (by pay [a,b])

end State.Safe

end OAI.NumberTheory.EllipticRank.Inv.Palette
