module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream.SlotCircuit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Machine
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Growth.Grow

/-! Slot capacity asymptotics. -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Compress Params _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex.Stream Filter

variable (p : Params)

@[expose] public section

/-- Charge rate (per unit slot capacity). -/
def fee := p.q * hpow p.n (p.a/4)

/-- Window allowance rate. -/
def calls := 2*p.q / bw p + 1

def Allowed (m : ℕ) : Prop := reserve p ≤ m ∧ m ≤ p.h ^ 2

structure SlotOK : Prop where
  bounds : Bounds p
  key : Thin (p.h/4) (Key p)
  capacity {m} : Allowed p m → count p m ≤ m * calls p
  slot {m} : Allowed p m → ∃ s : Sorter p m, Easy (m * fee p) (tensor s)

end

lemma thin_fun {I α : Type} [Fintype I] [View α] {k} (h : Thin k α) :
    Thin (Fintype.card I * k) (I → α) := by
  simpa using Thin.pi (fun _ : I ↦ h)


lemma cells (m) (over : p.headerBits + 1 + p.portCount ≤ m) :
    Fintype.card (Cell p m) ≤ m * (2*p.q) := by
  simp only [Cell,Head,Raw.Pos,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fin,Port,Lane]
  rw [← add_assoc, ← mul_add]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ over) _).trans_eq (by ring)

lemma capacity' {m} (over : p.headerBits + 1 + p.portCount ≤ m) :
    count p m ≤ m * calls p := by
  rw [count, ceilDiv_le_iff_le_mul (show 0 < bw p from Nat.pow_pos (by decide)),
    mul_comm, mul_assoc,calls,Nat.succ_mul]
  exact (cells _ _ over).trans (Nat.mul_le_mul_left _
    (Nat.lt_div_mul_add (show 0 < bw p from Nat.pow_pos (by decide))).le)

local macro "scales" : tactic => `(tactic|
  grow [bw,sbits,wordMax,statMax,reserve,fee,portCount,headerBits])

variable (k s c : ℕ) (a : ℚ) (ha : 0 < a) (ha' : a < 1/10000)

set_option maxHeartbeats 1000000

set_option exponentiation.threshold 16511 in
lemma room (k s c) (a : ℚ) (ha : 0 < a) :
    ∀ᶠ n in large, let p := Params.mk k a s c n
      ∀ m, Allowed p m →
        ∃ b, Room b p m ∧ b.H = n^6 ∧ b.tier 250 ≤ m * fee p := by
  abegin n 24 =>
    intro p m ok
    let h := n^6
    have hb : 2^20 ≤ h := by scales
    have dd : 128 ≤ 16384 := by decide
    let a₀ := m * (2*p.q)
    have lo : reserve p * (2*p.q) ≤ a₀ := Nat.mul_le_mul_right _ ok.1
    have pos : 1 ≤ a₀ := le_trans (by scales) lo
    have bits : h^16511 * a₀^(16511/16384) < 2^h := by
      rw [show 16511/16384 = 1 by rfl, pow_one]
      have gap : h^16511 * (p.h^2 * (2*p.q)) < 2^h := by scales
      exact (Nat.mul_le_mul_left (h^16511) (Nat.mul_le_mul_right (2*p.q) ok.2)).trans_lt gap
    let b := Board.ofDiv _ _ _ hb dd pos bits
    have hH : b.H = h := Board.ofDiv_H ..
    refine ⟨b, ?_, hH, ?_⟩
    · have ma : a₀ ≤ b.M := by
        rw [Board.M,Board.ofDiv_W,show 16384/16384 = 1 by rfl,pow_one]
        exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (le_trans (by decide) hb))
      have small := lo.trans ma
      have low (y) (h : y ≤ reserve p * (2*p.q)) : y ≤ b.M := h.trans small
      constructor
      · rw [hH]; scales
      · rw [hH]; scales
      · apply low; scales
      · exact ok.2.trans (low _ (by scales))
      · apply low; scales
      · apply low; scales
      · apply low; scales
      · apply low; scales
      · rw [Nat.card_prod, Nat.card_fin,Nat.card_fin]; apply low; scales
      · rw [Nat.card_prod, Nat.card_fin,Nat.card_fin]; apply low; scales
      · rw [Nat.card_eq_fintype_card]
        exact (cells _ _ (le_trans (by scales) ok.1)).trans ma
      · rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,
          Fintype.card_option,Fintype.card_fin]
        apply low; scales
      · rw [Nat.card_prod, Nat.card_fin,Nat.card_fin]
        exact (Nat.mul_le_mul_left m (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide))).trans ma
      · rw [Nat.card_prod, Nat.card_fin,Nat.card_fin]; apply low; scales
    · rw [Board.tier, hH, Board.L, Board.ofDiv_W, show 16511/16384 = 1 by rfl,pow_one]
      unfold a₀
      rw [mul_left_comm _ m, mul_assoc]
      exact Nat.mul_le_mul_left _ (by scales)

include ha ha' in
public theorem slot_ok : ∀ᶠ n in large, SlotOK (Params.mk k a s c n) := by
  abegin n =>
    let p := Params.mk k a s c n
    have g : ∀ m, Allowed p m → ∃ b, Room b p m ∧ b.H=n^6 ∧ b.tier 250 ≤ m*fee p :=
      by abig; exact room k s c a ha
    constructor
    · constructor
      · scales
      · scales
      · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
          Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
        scales
    · obtain ⟨b,r,h,_⟩ := g (reserve p) ⟨le_rfl,by scales⟩
      refine (thin_fun (thin_fun r.thin)).mono ?_
      rw [Fintype.card_fin,Fintype.card_fin,h]
      scales
    · intro m hm
      apply capacity'
      exact le_trans (by scales) hm.1
    · intro m hm
      obtain ⟨b,r,_,fee⟩ := g m hm
      obtain ⟨sort,e⟩ := r.slot
      exact ⟨sort,e.mono fee⟩
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex
