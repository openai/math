module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier.Stair
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-!
# External tensor of integer chains
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier

variable {L M N : Type*} [CompleteLattice L] [CompleteLattice M] [CompleteLattice N]
  {k l : ℕ}


namespace Stair

open NumberTheory.Langlands

def decks (k l n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k+1)) ×ˢ (Finset.range (l+1))).filter fun p => n ≤ p.1 + p.2

lemma mem_decks {p : ℕ × ℕ} {n : ℕ} :
    p ∈ decks k l n ↔ (p.1 ≤ k ∧ p.2 ≤ l) ∧ n ≤ p.1 + p.2 := by
  simp [decks]

variable [Ranked L] [Ranked M] [Ranked N]
    (P : IndepPair L M N) (f : Stair L k) (g : Stair M l)

def tensor : Stair N (k+l) where
  rung n := (decks k l n).sup fun p => P.rect (f.rung p.1) (g.rung p.2)
  anti := by
    intro m n h
    apply Finset.sup_mono
    intro p hp
    obtain ⟨h1,h2⟩ := mem_decks.mp hp
    exact mem_decks.mpr ⟨h1,h.trans h2⟩
  zero := by
    apply top_unique
    have h : (0,0) ∈ decks k l 0 := by simp [mem_decks]
    exact Finset.le_sup_of_le h (by simp [f.zero, g.zero])
  tail h := bot_unique (Finset.sup_le fun p hp => by have := mem_decks.mp hp; omega)

lemma rung_tensor (n : ℕ) : (f.tensor P g).rung n =
    (decks k l n).sup fun p => P.rect (f.rung p.1) (g.rung p.2) := rfl

lemma le_tensor {i j n : ℕ} (h : n ≤ i + j) :
    P.rect (f.rung i) (g.rung j) ≤ (f.tensor P g).rung n := by
  rcases lt_or_ge k i with hi | hi
  · rw [f.tail hi, P.bot_rect]; exact bot_le
  rcases lt_or_ge l j with hj | hj
  · rw [g.tail hj, P.rect_bot]; exact bot_le
  rw [rung_tensor]
  have hm : (i,j) ∈ decks k l n := mem_decks.mpr ⟨⟨hi,hj⟩,h⟩
  exact Finset.le_sup_of_le hm le_rfl

lemma score_tensor [CutOK L] [CutOK M] [CutOK N] :
    (f.tensor P g).score = P.tensor f.score g.score := by
  apply le_antisymm
  · intro t
    rw [ge_score, rung_tensor]
    apply Finset.sup_le
    rintro ⟨i,j⟩ h
    have ht : t ≤ i + (j : ℝ) := by simpa using Nat.ceil_le.mp (mem_decks.mp h).2
    rw [f.rung_eq, g.rung_eq]
    exact (P.rect_le_ge_tensor ..).trans ((P.tensor _ _).ge_antitone ht)
  · rw [P.tensor_le_iff]
    intro x y
    rw [ge_score, ge_score, ge_score]
    exact le_tensor P f g (Nat.ceil_le.mpr (by
      rw [Nat.cast_add]; exact add_le_add (Nat.le_ceil _) (Nat.le_ceil _)))

end Stair

end OAI.ArithmeticGeometry.Langlands.Viaduct.Carrier
