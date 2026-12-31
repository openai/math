module

public import OAI.NumberTheory.Langlands.Newton

/-!
# Recovery of multisets from positive power sums

Assuming zero is not in support; no cardinality equality needed.
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
  (s t : Multiset R)

theorem eq_of_powerSum_eq_pos_le (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ i, 0 < i → i ≤ max s.card t.card → s.powerSum i = t.powerSum i) :
    s = t := by
  classical
  let n := max s.card t.card
  let f (u : Multiset R) := u + replicate (n - u.card) 0
  have hc (u : Multiset R) (hu : u.card ≤ n) : (f u).card = n := by
    simp [f, Nat.add_sub_of_le hu]
  have cs := hc s (le_max_left ..)
  have hg (u : Multiset R) (hu : 0 ∉ u) : (f u).filter (· ≠ 0) = u := by
    have hf : u.filter (· ≠ 0) = u :=
      filter_eq_self.mpr (by rintro _ hx rfl; exact hu hx)
    simp [f, hf]
    exact fun _ ha => (mem_replicate.mp ha).2
  have hf : f s = f t := by
    refine eq_of_powerSum_eq _ _ (cs.trans (hc t (le_max_right ..)).symm) ?_
    rw [cs]
    intro i hi hi'
    have hz (k : ℕ) : (replicate k (0 : R)).powerSum i = 0 := by simp [powerSum, hi.ne']
    simp only [f, add_powerSum, hz, h i hi hi']
  rw [← hg s hs, ← hg t ht, hf]

theorem eq_of_powerSum_eq_pos (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ i, 0 < i → s.powerSum i = t.powerSum i) :
    s = t :=
  eq_of_powerSum_eq_pos_le s t hs ht fun i hi _ => h i hi

end OAI.NumberTheory.Langlands.Extensions.Multiset
