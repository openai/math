module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Lattice
public import OAI.NumberTheory.Langlands.RankedBasic
import Mathlib.Tactic.Linarith

/-!
# Gaps and finite joins
-/

@[expose] public section

noncomputable section

namespace OAI.Combinatorics.Langlands

open NumberTheory.Langlands

variable {α : Type*} [Lattice α] [Ranked α] {x y : α}

theorem gap_sup₂ (x y u v : α) : gap (x ⊔ y) (u ⊔ v) ≤ gap x u + gap y v :=
  (le_add_of_nonneg_right (gap_nonneg (x ⊓ y) (u ⊓ v))).trans (gap_sup_add_gap_inf ..)

theorem gap_inf₂ (x y u v : α) : gap (x ⊓ y) (u ⊓ v) ≤ gap x u + gap y v :=
  (le_add_of_nonneg_left (gap_nonneg (x ⊔ y) (u ⊔ v))).trans (gap_sup_add_gap_inf ..)

theorem gap_sup₂_left (x y z : α) : gap (x ⊔ y) z ≤ gap x z + gap y z := by
  simpa only [sup_idem] using gap_sup₂ x y z z

theorem gap_inf₂_right (x y z : α) : gap x (y ⊓ z) ≤ gap x y + gap x z := by
  simpa only [inf_idem] using gap_inf₂ x x y z

/-- Conditional chain rule. -/
theorem gap_chain (x y z : α) : gap (x ⊔ y) z = gap x (y ⊔ z) + gap y z := by
  simp only [gap_eq, sup_assoc, sub_add_sub_cancel]

theorem sub_rk_le_gap (x y : α) : rk x - rk y ≤ gap x y :=
  sub_le_sub_left (rk_mono inf_le_right) _

theorem gap_sup₂_eq (x y : α) : gap (x ⊔ y) y = gap x y := by
  simp only [gap_chain, sup_idem, gap_self, add_zero]

variable {ι : Type*} [OrderBot α]

theorem gap_bot_left (x : α) : gap ⊥ x = 0 := gap_eq_zero.mpr bot_le

theorem gap_sup (s : Finset ι) (f g : ι → α) :
    gap (s.sup f) (s.sup g) ≤ ∑ i ∈ s, gap (f i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty, gap_self, Finset.sum_empty, le_refl]
  | insert i s hi ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hi]
    exact (gap_sup₂ ..).trans (add_le_add le_rfl ih)

theorem gap_sup_left (s : Finset ι) (f : ι → α) (x : α) :
    gap (s.sup f) x ≤ ∑ i ∈ s, gap (f i) x :=
  (gap_anti_right (Finset.sup_le fun _ _ => le_refl x) _).trans (gap_sup s f (fun _ => x))

theorem gap_sup_cond (s : Finset ι) (f g : ι → α) (x : α) :
    gap (s.sup f) (s.sup g ⊔ x) ≤ ∑ i ∈ s, gap (f i) (g i ⊔ x) :=
  (gap_sup_left ..).trans <| Finset.sum_le_sum fun _ hi =>
    gap_anti_right (sup_le_sup (Finset.le_sup hi) le_rfl) _

theorem gap_sup_cond_sub (s : Finset ι) (f g : ι → α) (x : α) :
    gap (s.sup f) x - gap (s.sup g) x ≤ ∑ i ∈ s, gap (f i) (g i ⊔ x) := by
  rw [sub_le_iff_le_add]
  exact (gap_mono_left le_sup_left x).trans (by
    rw [gap_chain]
    exact add_le_add (gap_sup_cond s f g x) le_rfl)

/-- If big blocks have low redundancy then passing to smaller blocks preserves it. -/
theorem gap_redundancy_mono (s : Finset ι) (f g : ι → α) (x : α)
    (h : ∀ i ∈ s, f i ≤ g i ⊔ x) :
    ∑ i ∈ s, gap (f i) x - gap (s.sup f) x ≤
    ∑ i ∈ s, gap (g i) x - gap (s.sup g) x := by
  suffices gap (s.sup g) x - gap (s.sup f) x ≤
      ∑ i ∈ s, gap (g i) x - ∑ i ∈ s, gap (f i) x by linarith only [this]
  rw [← Finset.sum_sub_distrib]
  refine (gap_sup_cond_sub s g f x).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [le_sub_iff_add_le, ← gap_chain]
  exact (gap_mono_left (sup_le le_sup_left (h i hi)) x).trans_eq (gap_sup₂_eq _ _)

end OAI.Combinatorics.Langlands
