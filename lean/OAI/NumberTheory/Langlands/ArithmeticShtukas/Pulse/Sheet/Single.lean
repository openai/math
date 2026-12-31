module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Defs

/-! Single intervals. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

variable {ι : Type} (i : ι) (a z : ℝ)

/-- One exposure. -/
def single : Sheet ι Unit :=
  ⟨fun _ => i, fun _ => a, fun _ => z⟩

open Classical in
lemma count_single (u : ℝ) (j : ι) :
    (single i a z).count u j = if i = j ∧ u ∈ Set.Ioc a z then 1 else 0 := by
  simp [count, single, band]

lemma total_single : (single i a z).total = max (z - a) 0 := by
  simp [total, single, len]

lemma count_single_pos (u : ℝ) (j : ι) :
    0 < (single i a z).count u j ↔ i = j ∧ u ∈ Set.Ioc a z := by
  rw [count_single]; split <;> simp_all

lemma count_single_mono {i : ι} {a z b y : ℝ} (hab : a ≤ b) (hyz : y ≤ z) :
    (single i b y).count ≤ (single i a z).count := by
  intro u j
  rw [count_single, count_single]
  split
  · next h => rw [ite_eq_left ⟨h.left, Set.Ioc_subset_Ioc hab hyz h.right⟩]
  · exact Nat.zero_le _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
