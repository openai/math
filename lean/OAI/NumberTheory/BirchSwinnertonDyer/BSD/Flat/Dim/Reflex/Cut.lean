module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
Offsets and location in variable-width segments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex

open Finset

variable {I : Type} [Fintype I] [LinearOrder I]
variable (f : I → ℕ)

def start (i : I) : ℕ := ∑ j with j < i, f j

lemma start_lt (i : I) {k} (hk : k < f i) :
    start f i + k < ∑ j, f j := by
  have : start f i + f i ≤ ∑ j, f j := by
    rw [add_comm]
    unfold start
    rw [← sum_insert (a := i) (by simp)]
    apply sum_le_sum_of_subset (subset_univ _)
  omega

lemma end_le {i j} (h : i < j) : start f i + f i ≤ start f j := by
  rw [add_comm]
  unfold start
  rw [← sum_insert (a := i) (by simp)]
  apply sum_le_sum_of_subset
  simpa [insert_subset_iff] using And.intro h (show
    univ.filter (· < i) ⊆ univ.filter (· < j) from fun _ h0 ↦
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h0).2.trans h⟩)


lemma interval_unique {p i j} (h : start f i ≤ p ∧ p < start f i + f i)
    (h' : start f j ≤ p ∧ p < start f j + f j) : i = j := by
  rcases lt_trichotomy i j with hij|hij|hij
  · have := end_le f hij
    omega
  · exact hij
  · have := end_le f hij
    omega

lemma interval_exists {p} (hp : p < ∑ j, f j) :
    ∃ i, start f i ≤ p ∧ p < start f i + f i := by
  let e (ik : Σ i, Fin (f i)) : Fin (∑ j, f j) :=
    ⟨start f ik.1 + ik.2, start_lt _ _ ik.2.2⟩
  have h : Function.Bijective e := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    have h' : start f i + k.val = start f j + l.val := congrArg Fin.val h
    obtain rfl := interval_unique f (p := start f i + k) (i := i) (j := j)
      (by omega) (by omega)
    obtain rfl : k = l := Fin.ext (Nat.add_left_cancel h')
    rfl
  obtain ⟨⟨i,k⟩,h⟩ := h.surjective ⟨p,hp⟩
  have : start f i + k.val = p := congrArg Fin.val h
  exact ⟨i,by omega⟩

def locate (p : ℕ) : Option I :=
  if hp : p < ∑ j, f j then some (interval_exists f hp).choose else none

lemma locate_none (p) : locate f p = none ↔ ∑ j, f j ≤ p := by
  simp [locate]


lemma locate_some (p i) : locate f p = some i ↔ start f i ≤ p ∧ p < start f i + f i := by
  constructor
  · unfold locate
    split
    · rintro h
      cases h
      rename_i hp
      exact (interval_exists f hp).choose_spec
    · simp
  · intro h
    have hp := start_lt f i (k := p-start f i) (by omega)
    have hp' : p < ∑ j, f j := by omega
    rw [locate, _root_.dite_eq_left hp', interval_unique f (interval_exists f hp').choose_spec h]

lemma locate_start (i) {k} (hk : k < f i) : locate f (start f i + k) = some i :=
  (locate_some ..).mpr (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Reflex
