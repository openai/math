module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormOperations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Separated lines -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint

open scoped Ac
open Form

variable {R : Arith} {X Y : R.C} {a b c : R.UnitForm}

/-- Comaximal negative lines. -/
def Apart (a b : R.UnitForm) := IsLUB {a, b} 0

namespace Apart

variable (h : Apart a b)
include h

theorem left : a ≤ 0 := h.1 (by simp)
theorem right : b ≤ 0 := h.1 (by simp)
theorem sum_nonpos : a + b ≤ 0 := add_nonpos h.left h.right

theorem symm : Apart b a := by rw [Apart, Set.pair_comm]; exact h

theorem of_le (hb : b ≤ c) (hc : c ≤ 0) : Apart a c := by
  constructor
  · rintro x (rfl|rfl); exact h.left; exact hc
  · intro d hd
    apply h.2
    rintro x (rfl|rfl)
    · exact hd (by simp)
    · exact hb.trans (hd (by simp))

theorem join (U : Sb X) : eclipse a U ⊔ eclipse b U = U := by
  rw [← lub h.left h.right h, zero_eclipse]

theorem meet (U : Sb X) : eclipse (a+b) U = eclipse a U ⊓ eclipse b U := by
  apply le_antisymm
  · exact le_inf (Tint.of_le (add_le_of_nonpos_right h.right) h.left U)
      (Tint.of_le (add_le_of_nonpos_left h.left) h.right U)

  · rw [← h.join (_ ⊓ _)]
    apply sup_le
    · rw [add_eclipse h.left h.right]
      exact eclipse_monotone _ inf_le_right
    · rw [add_comm, add_eclipse h.right h.left]
      exact eclipse_monotone _ inf_le_left

theorem lower : IsGLB {a, b} (a + b) := by
  constructor
  · rintro x (rfl|rfl)
    · exact add_le_of_nonpos_right h.right
    · exact add_le_of_nonpos_left h.left
  · intro x hx
    have h₁ : x ≤ a := hx (by simp)
    have h₂ : x ≤ b := hx (by simp)
    rw [← R.unit.shadow_le_shadow (h₁.trans h.left) h.sum_nonpos,
      ← unit, ← unit, h.meet]
    exact le_inf (Tint.of_le h₁ h.left _) (Tint.of_le h₂ h.right _)

theorem add_right (k : Apart a c) : Apart a (b + c) := by
  rw [Apart, R.unit.isLUB_iff_shadow h.left (show b + c ≤ (0 : R.UnitForm) from add_nonpos h.right k.right)
      (show (0 : R.UnitForm) ≤ R.unit.form from le_rfl),
    ← unit, ← unit, ← unit, zero_eclipse]
  refine le_antisymm ?_ le_top
  refine le_trans (h.join ⊤).ge (sup_le le_sup_left ?_)
  rw [← k.join (eclipse b _)]
  refine sup_le (le_trans (eclipse_monotone _ le_top) le_sup_left) ?_
  rw [← add_eclipse k.right h.right, add_comm c b]
  exact le_sup_right

omit h

theorem trivial (ha : a ≤ 0) : Apart a 0 :=
  ⟨by rintro x (rfl|rfl); exact ha; exact le_rfl, fun _ hh => hh (by simp)⟩

variable {ι : Type*}


theorem sum_right (ha : a ≤ 0) (s : Finset ι) (f : ι → R.UnitForm)
    (hf : ∀ i ∈ s, Apart a (f i)) : Apart a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using trivial ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at hf
    exact hf.1.add_right (ih hf.2)

theorem sum_meet (s : Finset ι) (f : ι → R.UnitForm)
    (hf : ∀ i, f i ≤ 0)
    (hp : Pairwise fun i j => Apart (f i) (f j))
    (V U : Sb X) :
    V ≤ eclipse (∑ i ∈ s, f i) U ↔ V ≤ U ∧ ∀ i ∈ s, V ≤ eclipse (f i) U := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have k := sum_right (hf i) s f (fun _ hj => hp (ne_of_mem_of_not_mem hj hi).symm)
    rw [Finset.sum_insert hi, k.meet, le_inf_iff, ih, Finset.forall_mem_insert]
    exact and_left_comm

end Apart
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint
