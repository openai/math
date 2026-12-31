module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Asym

/-!
# Negligible bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

namespace IsScale.Le

variable {α κ : Type*} {l : Filter α} {s : α → ℝ} {S : IsScale l s}
  {f g : α → ℝ}

theorem add0 (h : S.Le f (fun _ => 0)) (h' : S.Le g (fun _ => 0)) :
    S.Le (fun i => f i + g i) (fun _ => 0) := by
  simpa only [add_zero] using h.add h'

theorem mul_right0 (h : S.Le f (fun _ => 0)) {c : ℝ} (hc : 0 ≤ c) :
    S.Le (fun i => f i * c) (fun _ => 0) := by
  simpa only [zero_mul] using h.mul_right (u := fun _ => c) (C := c)
    (.of_forall fun _ => ⟨hc, le_rfl⟩)

theorem sum0 [Fintype κ] {f : κ → α → ℝ} (h : ∀ j, S.Le (f j) (fun _ => 0)) :
    S.Le (fun i => ∑ j, f j i) (fun _ => 0) := by
  classical
  generalize (Finset.univ : Finset κ) = t
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .refl S _
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add0 ih

theorem force [l.NeBot] (h : S.Le f (fun _ => 0)) {a b : ℝ}
    (e : ∀ᶠ i in l, |a * s i - b * s i| ≤ f i) : a = b := by
  apply le_antisymm <;> apply S.le_const_iff.mp <;> apply h.transfer
  all_goals
    filter_upwards [e] with i hi
    rw [sub_zero]
  exacts [(abs_sub_le_iff.mp hi).1, (abs_sub_le_iff.mp hi).2]
end IsScale.Le
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
