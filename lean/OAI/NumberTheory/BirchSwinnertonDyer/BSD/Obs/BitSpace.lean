module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs.Digits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Products of balanced observations

We use entropy in nats for observations on finite alphabets with uniform law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs

/-- Has the cardinality of a finite power of the binary alphabet. -/
class BitSpace (α : Type) : Prop where
  pow2 : ∃ n : ℕ, Nat.card α = 2 ^ n

namespace BitSpace

variable {α β : Type} [BitSpace α]

theorem card_pos (α : Type) [BitSpace α] : 0 < Nat.card α := by
  obtain ⟨n, hn⟩ := BitSpace.pow2 (α := α)
  rw [hn]
  exact pow_pos (by decide) _

theorem finite : Finite α := (Nat.card_pos_iff.mp (card_pos α)).2

theorem nonempty (α : Type) [BitSpace α] : Nonempty α :=
  (Nat.card_pos_iff.mp (card_pos α)).1

instance [BitSpace β] : BitSpace (α × β) := by
  obtain ⟨n, hn⟩ := BitSpace.pow2 (α := α)
  obtain ⟨m, hm⟩ := BitSpace.pow2 (α := β)
  exact ⟨n+m, by rw [Nat.card_prod, hn, hm, pow_add]⟩

instance : BitSpace Unit := ⟨0, by simp⟩
instance : BitSpace Bool := ⟨1, by simp⟩

end BitSpace

/-- A nonempty finite alphabet. -/
class FinAlphabet (α : Type) : Prop where
  pos : 0 < Nat.card α

namespace FinAlphabet

instance (priority := low) {α : Type} [BitSpace α] : FinAlphabet α := ⟨BitSpace.card_pos α⟩

theorem card_pos (α : Type) [FinAlphabet α] : 0 < Nat.card α := pos

theorem finite {α : Type} [FinAlphabet α] : Finite α := (Nat.card_pos_iff.mp (card_pos α)).2

theorem nonempty (α : Type) [FinAlphabet α] : Nonempty α :=
  (Nat.card_pos_iff.mp (card_pos α)).1

theorem of (α : Type) [Nonempty α] [Finite α] : FinAlphabet α := ⟨Nat.card_pos⟩

instance {α β : Type} [FinAlphabet α] [FinAlphabet β] : FinAlphabet (α × β) :=
  ⟨by rw [Nat.card_prod]; exact mul_pos pos pos⟩

end FinAlphabet

variable {α β : Type} (o : Obs α) (p : Obs β)

theorem card_prod (a : α) (b : β) :
    Nat.card {x : α × β // o a x.1 ∧ p b x.2} =
    Nat.card {a' // o a a'} * Nat.card {b' // p b b'} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr Equiv.subtypeProdEquivProd

/-- Observe each component separately. -/
def prod : Obs (α × β) where
  rel a b := o a.1 b.1 ∧ p a.2 b.2
  equivalence := ⟨fun _ => ⟨o.refl _, p.refl _⟩, fun h => ⟨o.symm h.1, p.symm h.2⟩,
    fun h k => ⟨o.trans h.1 k.1, p.trans h.2 k.2⟩⟩
  balanced a b := by rw [card_prod, card_prod, o.balanced a.1 b.1, p.balanced a.2 b.2]

@[simp] theorem prod_rel (a b : α × β) : o.prod p a b ↔ o a.1 b.1 ∧ p a.2 b.2 := .rfl

theorem Digits.prod {o : Obs α} {p : Obs β} {q m n : ℕ} (ho : o.Digits q m)
    (hp : p.Digits q n) : (o.prod p).Digits q (m+n) := fun a => by
  simp only [prod_rel, card_prod]
  rw [pow_add, mul_mul_mul_comm, ho, hp, Nat.card_prod]

/-- Labels of possible observed outcomes. -/
abbrev Output := Quotient (⟨o.rel, o.equivalence⟩ : Setoid α)

def out : α → o.Output := Quotient.mk _

@[simp] theorem out_eq (a b : α) : o.out a = o.out b ↔ o a b := Quotient.eq

/-- Shannon entropy for a balanced observation. -/
def entropy : ℝ := Real.log (Nat.card o.Output)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Obs
