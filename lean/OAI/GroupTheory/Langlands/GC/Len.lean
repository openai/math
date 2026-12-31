module

public import OAI.GroupTheory.Langlands.GC.Size
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.PGroup

/-!
# Multiplicity of p in cardinality
-/

@[expose] public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC

variable (p : ℕ)

/-- Multiplicity (zero for infinite type). -/
def len (A : Type) := (Nat.card A).factorization p

variable {A B C : Type}

theorem len_eq (h : Nat.card A = Nat.card B) : len p A = len p B := by
  rw [len,len,h]

theorem len_unique (A : Type) [Subsingleton A] [Nonempty A] : len p A = 0 := by
  simp [len]

theorem len_prime_pow [Fact p.Prime] {n : ℕ} (h : Nat.card A = p ^ n) : len p A = n := by
  rw [len,h,Nat.factorization_pow_self Fact.out]

theorem len_mul (h : Nat.card A = Nat.card B * Nat.card C) (hne : Nat.card A ≠ 0) :
    len p A = len p B + len p C := by
  rw [h, mul_ne_zero_iff] at hne
  rw [len,h,Nat.factorization_mul hne.1 hne.2]
  rfl

theorem len_pow {n : ℕ} (h : Nat.card A = Nat.card B ^ n) :
    len p A = n * len p B := by
  rw [len,h,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,len]

variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {f : A →+ B} {g : B →+ C}

theorem len_exact [Finite B] (h : Function.Exact f g) :
    len p B = len p f.range + len p g.range :=
  len_mul p (card_exact h) Nat.card_pos.ne'

theorem SES.len_add [Finite B] (h : SES f g) :
    len p B = len p A + len p C :=
  len_mul p h.card Nat.card_pos.ne'

theorem card_eq_len [Fact p.Prime] [Finite A] (h : ∃ n : ℕ, ∀ x : A, p^n • x = 0) :
    Nat.card A = p ^ len p A := by
  obtain ⟨n,h⟩ := h
  have pg : IsPGroup p (Multiplicative A) := fun x ↦ ⟨n,h x⟩
  obtain ⟨k,e⟩ : ∃ k, Nat.card A = p ^ k := pg.exists_card_eq
  rwa [len_prime_pow p e]

end OAI.GroupTheory.Langlands.GC
