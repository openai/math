module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic

/-!
# Sums over possibly infinite sets
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.ZilberPink

variable {α β : Type*}

/-- Bound for the total weight of every finite subset. -/
def WeightBound (w : α → ℕ) (P : α → Prop) (n : ℕ) : Prop :=
  ∀ s : Finset α, (∀ x ∈ s, P x) → ∑ x ∈ s, w x ≤ n

namespace WeightBound

variable {w : α → ℕ} {v : β → ℕ} {P : α → Prop} {Q : β → Prop} {m n : ℕ}

theorem mono (h : WeightBound w P m) (le : m ≤ n) :
    WeightBound w P n :=
  fun s sub => (h s sub).trans le

theorem subset {P' : α → Prop} (h : WeightBound w P n) (sub : ∀ x, P' x → P x) :
    WeightBound w P' n :=
  fun s ss => h s fun x mem => sub x (ss x mem)

theorem finset {t : Finset α} (h : ∑ x ∈ t, w x ≤ n) :
    WeightBound w (· ∈ t) n :=
  fun _ sub => (Finset.sum_le_sum_of_subset (fun _ => sub _)).trans h

/-- Dominate by a space already satisfying the bound. -/
theorem cover (h : WeightBound v Q n) (R : β → α → Prop)
    (all : ∀ x, P x → ∃ y, Q y ∧ R y x)
    (inner : ∀ y, Q y → WeightBound w (R y) (v y)) :
    WeightBound w P n := by
  classical

  intro s sub
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice
    (fun x : s => all x.val (sub _ x.property))
  let t := s.attach.image f
  have ht (y : β) (mem : y ∈ t) : Q y := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
    exact (hf x).1
  calc
    _ ≤ ∑ x ∈ s, ∑ y ∈ t, if R y x then w x else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      let x' : s := ⟨x,hx⟩
      have hy : f x' ∈ t := Finset.mem_image_of_mem _ (Finset.mem_attach ..)
      simpa [show R (f x') x from (hf x').2] using
        (Finset.single_le_sum (f := fun y => if R y x then w x else 0)
          (fun _ _ => Nat.zero_le _) hy)
    _ ≤ ∑ y ∈ t, v y := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y hy => ?_
      rw [← Finset.sum_filter]
      exact inner y (ht y hy) _ fun _ hm => (Finset.mem_filter.mp hm).2
    _ ≤ _ := h _ ht

/-- Transfer along a weight-nonincreasing map, possibly using only part of the source. -/
theorem image (h : WeightBound v Q n) (f : β → α)
    (all : ∀ x, P x → ∃ y, Q y ∧ f y = x ∧ w x ≤ v y) :
    WeightBound w P n := by
  apply h.cover (fun y x => f y = x ∧ w x ≤ v y) all
  intro y _ s sub
  obtain he | ⟨x,hx⟩ := s.eq_empty_or_nonempty
  · simp [he]
  · rw [Finset.sum_eq_single_of_mem x hx (by
        intro z hz ne
        exact False.elim (ne ((sub z hz).1.symm.trans (sub x hx).1)))]
    exact (sub x hx).2

/-- For positive weights, obtain an actual finite list. -/
theorem exists_finset (h : WeightBound w P n) (pos : ∀ x, P x → 0 < w x) :
    ∃ s : Finset α, (∀ x, x ∈ s ↔ P x) ∧ ∑ x ∈ s, w x ≤ n := by
  classical
  have hf : Set.Finite {x | P x} := by
    by_contra hi
    obtain ⟨s, sub, hs⟩ := Set.Infinite.exists_subset_card_eq hi (n+1)
    have sub' : ∀ x ∈ s, P x := fun _ hx => sub hx
    have : s.card ≤ n := calc
      _ = ∑ _ ∈ s, 1 := by simp
      _ ≤ ∑ x ∈ s, w x := Finset.sum_le_sum fun x hx => pos x (sub' x hx)
      _ ≤ _ := h _ sub'
    omega
  exact ⟨hf.toFinset, fun _ => hf.mem_toFinset, h _ fun _ => hf.mem_toFinset.mp⟩

end WeightBound
end OAI.AlgebraicGeometry.ZilberPink
