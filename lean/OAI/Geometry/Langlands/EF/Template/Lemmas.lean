module

public import OAI.Geometry.Langlands.EF.TemplateAPI
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Elementary template bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Template

variable {V D S : Type} {p : D → Bool → V} {q : S → Bool → V} {x : D → ℕ}

theorem card_strings [Finite D] (x : D → ℕ) : Nat.card (Strings x) = 2 ^ (∑ᶠ e, x e) := by
  let := Fintype.ofFinite D
  rw [Strings, Nat.card_pi, finsum_eq_sum_of_fintype]
  simp [Finset.prod_pow_eq_pow_sum]

theorem card_pegs [Finite D] (x : D → ℕ) : Nat.card (Pegs x) = 2 ^ (2 * ∑ᶠ e, x e) := by
  let := Fintype.ofFinite D
  rw [Pegs, Nat.card_pi, finsum_eq_sum_of_fintype]
  simp [← pow_mul, Finset.prod_pow_eq_pow_sum, ← Finset.sum_mul, mul_comm]

theorem Gates.abs_value_le [Finite V] [Finite S] {y : S → ℕ}
    (g : Gates p q x y) (a : Pegs x) :
    |g.value a| ≤ 2 ^ (∑ᶠ e, y e) := by
  let := Fintype.ofFinite (Strings y)
  let := Fintype.ofFinite V
  rw [Gates.value, finsum_eq_sum_of_fintype]
  calc
    _ ≤ ∑ b, |∏ᶠ v, g.table v a (paired b)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : Strings y, (1 : ℤ) := Finset.sum_le_sum fun b _ => by
      rw [finprod_eq_prod_of_fintype, Finset.abs_prod]
      exact Finset.prod_le_one₀ (by simp) fun _ _ => g.bound ..
    _ = _ := by simp [← Nat.card_eq_fintype_card, card_strings]

theorem Packet.card_le [Finite S] (t : Packet p q x) {A B : ℕ}
    (h : ∀ r ∈ t.records, r.1.natAbs ≤ A ∧ ∀ e, r.2 e ≤ B) :
    t.records.card ≤ (2 * A + 1) * (B + 1) ^ (Nat.card S) := by
  let f : t.records → Fin (2 * A + 1) × (S → Fin (B + 1)) :=
    fun r => (⟨(r.val.1 + A).toNat, by have := (h _ r.2).1; omega⟩,
      fun e => ⟨r.val.2 e, Nat.lt_succ_of_le ((h _ r.2).2 e)⟩)
  have hf : Function.Injective f := by
    intro r s he
    apply Subtype.ext
    apply Prod.ext
    · have h1 := (h _ r.2).1
      have h2 := (h _ s.2).1
      have e : (r.val.1 + A).toNat = (s.val.1 + A).toNat :=
        congr_arg (fun t => t.1.val) he
      omega
    · exact funext fun i => congr_arg (fun t => (t.2 i).val) he
  simpa [Nat.card_fun] using Nat.card_le_card_of_injective f hf

/-- Integrality after grouping by positive degree, automatically from exact expansion. -/
theorem integral_group {A : Type} [Finite A] (k : A → ℤ) (c : A → ℤ) (d : ℤ)
    (eq : (d : ℚ) = ∑ᶠ a, (2 : ℚ) ^ k a * c a) (P : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ∑ᶠ a, if (k a).toNat = P then
      (2 : ℚ) ^ (- ((-k a).toNat : ℤ)) * c a else 0 := by
  let := Fintype.ofFinite A
  rw [finsum_eq_sum_of_fintype] at eq ⊢
  cases P with
  | zero =>
    refine ⟨d - ∑ a, if (k a).toNat = 0 then 0 else (2 : ℤ) ^ (k a).toNat * c a, ?_⟩
    push_cast
    rw [eq, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split
    · rw [sub_zero, show -((-k a).toNat : ℤ) = k a by omega]
    · rw [← zpow_natCast, show ((k a).toNat : ℤ) = k a by omega, sub_self]
  | succ P =>
    refine ⟨∑ a, if (k a).toNat = P + 1 then c a else 0, ?_⟩
    push_cast
    apply Finset.sum_congr rfl
    intro a _
    split
    · rw [show -((-k a).toNat : ℤ) = 0 by omega, zpow_zero, one_mul]
    · rfl

end OAI.Geometry.Langlands.EF.Template
