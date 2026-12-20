module
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-! Isolated axis predicate in widths (used e.g. triangle). -/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm
variable {ι κ R : Type*} [Ring R] [StarRing R]
variable {A : Herm ι R} {i : ι} {r : R}

open Classical in
def Split (A : Herm ι R) (i : ι) (r : R) : Prop :=
  ∀ j, A j i = if j = i then r else 0

abbrev SplitFour (A : Herm ι R) (i : ι) : Prop := A.Split i 4

theorem split_iff [d : DecidableEq ι] : A.Split i r ↔ ∀ j, A j i = if j = i then r else 0 := by
  obtain rfl : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  rfl

theorem Split.diag (h : A.Split i r) : A i i = r := by simpa using h i

theorem Split.off (h : A.Split i r) {j} (hne : j ≠ i) : A j i = 0 := by simpa [hne] using h j

theorem Split.star (h : A.Split i r) : star r = r := by rw [← h.diag, swap]

theorem Split.row [DecidableEq ι] (h : A.Split i r) (j) : A i j = if j = i then r else 0 := by
  rw [← swap, split_iff.mp h j]
  split
  · exact h.star
  · exact star_zero _

theorem Split.res (f : κ → ι) (hf : Function.Injective f) {j} (h : A.Split (f j) r) :
    (A.res f).Split j r := by
  intro k
  classical
  simpa [res_apply, hf.eq_iff] using h (f k)

theorem Split.reindex (h : A.Split i r) (e : ι ≃ κ) : (A.reindex e).Split (e i) r :=
  Split.res _ e.symm.injective (by simpa)

theorem Split.block_left (h : A.Split i r) (B : Herm κ R) : (A.block B).Split (.inl i) r := by
  classical
  rintro (j|j)
  · simpa using h j
  · simp

theorem Split.block_right (h : A.Split i r) (B : Herm κ R) : (B.block A).Split (.inr i) r := by
  classical
  rintro (j|j)
  · simp
  · simpa using h j

theorem Split.pad (h : A.Split i r) (e : ι ↪ κ) : (A.pad e).Split (e i) r := by
  simpa [Herm.pad] using (h.block_left 0).reindex (padEquiv e)

theorem split_one (i : ι) : (1 : Herm ι R).Split i 1 := by
  classical
  exact fun j => one_apply _ _

theorem split_diag [TrivialStar R] (d : ι → R) (i : ι) : (diag d).Split i (d i) := by
  classical
  intro j
  rw [diag_apply]
  split <;> simp_all

end OAI.NumberTheory.BSD.Herm
