module

public import Mathlib.Analysis.Real.Cardinality

/-!
# Cardinal bounds for tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Cardinal

def bits : ℕ → Cardinal.{0}
  | 0 => ℵ₀
  | n+1 => 2 ^ bits n

lemma bits_big (n) : ℵ₀ ≤ bits n := by
  induction n with
  | zero => exact le_rfl
  | succ n h => exact h.trans (cantor _).le

/-- Encodable by a table on `bits n` bits. -/
def Tab (n : ℕ) (X : Type) : Prop := #X ≤ bits (n+1)

namespace Tab

variable {n : ℕ} {X Y : Type}

lemma next (h : Tab n X) : Tab (n+1) X :=
  le_trans h (cantor _).le

lemma pull (h : Tab n X) (f : Y → X) (hf : Function.Injective f) : Tab n Y :=
  (Cardinal.mk_le_of_injective hf).trans h

lemma countable [Countable X] : Tab n X :=
  mk_le_aleph0.trans (bits_big _)

lemma real : Tab 0 ℝ := by
  rw [Tab,mk_real, ← two_power_aleph0]
  exact le_rfl

lemma set (h : Tab n X) : Tab (n+1) (Set X) := by
  rw [Tab,mk_set]
  exact power_le_power_left two_ne_zero h

lemma sum (h : Tab n X) (h' : Tab n Y) : Tab n (X ⊕ Y) := by
  rw [Tab,mk_sum,lift_id,lift_id]
  exact Cardinal.add_le_of_le (bits_big _) h h'

lemma option (h : Tab n X) : Tab n (Option X) := by
  rw [Tab,mk_option]
  exact Cardinal.add_le_of_le (bits_big _) h (one_lt_aleph0.le.trans (bits_big _))

lemma prod (h : Tab n X) (h' : Tab n Y) : Tab n (X × Y) := by
  rw [Tab,mk_prod,lift_id,lift_id]
  exact Cardinal.mul_le_of_le (bits_big _) h h'

variable {Z : X → Type}

lemma sigma (h : Tab n X) (k : ∀ x, Tab n (Z x)) : Tab n (Sigma Z) := by
  rw [Tab,mk_sigma]
  apply le_trans (sum_le_sum _ (fun _ => bits (n+1)) k)
  rw [sum_const, lift_id, lift_id]
  exact Cardinal.mul_le_of_le (bits_big _) h le_rfl

lemma pi (h : #X ≤ bits n) (k : ∀ x, Tab n (Z x)) : Tab n (∀ x, Z x) := by
  rw [Tab,mk_pi]
  apply le_trans (prod_le_prod _ (fun _ => bits (n+1)) k)
  rw [prod_const, lift_id, lift_id, bits, ← power_mul]
  exact power_le_power_left two_ne_zero (Cardinal.mul_le_of_le (bits_big _) le_rfl h)

lemma many [Countable X] (k : ∀ x, Tab n (Z x)) : Tab n (∀ x, Z x) :=
  pi (mk_le_aleph0.trans (bits_big _)) k

lemma onBits (h : Tab n Y) (k : #X ≤ bits n) : Tab n (X → Y) :=
  pi k fun _ => h

lemma copies (h : Tab n Y) [Countable X] : Tab n (X → Y) :=
  many fun _ => h

end Tab
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
