module

public import Mathlib.Order.Filter.Basic

/-!
# Depth dominating precision
-/

@[expose] public section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
open Filter

structure Tick where
  n : ℕ
  j : ℕ
  pos : 0 < n

def fast : Filter Tick where
  sets := {s | ∃ c : ℕ, ∀ t : Tick, c*t.n ≤ t.j → t ∈ s}
  univ_sets := ⟨0,by simp⟩
  sets_of_superset := fun ⟨c,h⟩ e => ⟨c,fun t ht => e (h t ht)⟩
  inter_sets := fun ⟨c,h⟩ ⟨d,g⟩ => ⟨max c d,fun t ht =>
    ⟨h t ((Nat.mul_le_mul_right _ (le_max_left c d)).trans ht),
     g t ((Nat.mul_le_mul_right _ (le_max_right c d)).trans ht)⟩⟩

lemma eventually_fast (P : Tick → Prop) :
    (∀ᶠ t in fast, P t) ↔ ∃ c : ℕ, ∀ t : Tick, c*t.n ≤ t.j → P t := Iff.rfl

lemma fast_enough (a c b : ℕ) : ∀ᶠ t in fast, a*(c*t.n+b) ≤ t.j :=
  ⟨a*(c+b),fun t h => le_trans (by
    rw [Nat.mul_assoc,Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right b t.pos) _)) h⟩

lemma fast_min (b : ℕ) : ∀ᶠ t in fast, b ≤ t.j :=
  ⟨b,fun t h => (Nat.le_mul_of_pos_right b t.pos).trans h⟩

lemma fast_later {P : Tick → Prop} (h : ∀ᶠ t in fast, P t) :
    ∀ᶠ t in fast, ∀ j, t.j ≤ j → P { t with j } := by
  obtain ⟨c,h⟩ := h
  exact ⟨c,fun t e _ le => h _ (e.trans le)⟩

lemma fast_more {P : Tick → Prop} (h : ∀ᶠ t in fast, P t) :
    ∀ᶠ t in fast, P ⟨t.n+1,t.j,Nat.succ_pos _⟩ := by
  obtain ⟨c,h⟩ := h
  filter_upwards [fast_enough 1 c c] with t e
  apply h; simpa [Nat.mul_add] using e

lemma fast_half {P : Tick → Prop} (h : ∀ᶠ t in fast, P t) :
    ∀ᶠ t in fast, P { t with j := t.j/2 } := by
  obtain ⟨c,h⟩ := h
  filter_upwards [fast_enough 2 c 0] with t e
  apply h; change c*t.n ≤ t.j/2; omega

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
