module

public import OAI.NumberTheory.EffectiveVojta.GrowthComparison
import Mathlib.Algebra.BigOperators.Field

/-!
# Reading at a scale

Convenience relational form of “`st (x / s) = r`” keeping track of
modesty hypotheses.
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.Transfer

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure ReadAt (s x : R) (r : ℝ) : Prop where
  scale_pos : 0 < s
  modest : Modest s x
  eq : st (x / s) = r

namespace ReadAt

variable {s x y : R} {r t : ℝ}

lemma mono (hx : ReadAt s x r) (hy : ReadAt s y t) (h : x ≤ y) : r ≤ t := by
  rw [← hx.eq, ← hy.eq]
  exact hx.modest.limited_div.st_le hy.modest.limited_div
    (div_le_div_of_nonneg_right h hx.scale_pos.le)

lemma lt (hx : ReadAt s x r) (hy : ReadAt s y t) (h : r < t) : x < y :=
  lt_of_not_ge fun he => h.not_ge (hy.mono hx he)

lemma zero (hs : 0 < s) : ReadAt s 0 0 := ⟨hs, .zero, by simp⟩

lemma add (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x + y) (r + t) := by
  refine ⟨hx.scale_pos, hx.modest.add hy.modest, ?_⟩
  rw [add_div, hx.modest.limited_div.st_add hy.modest.limited_div, hx.eq, hy.eq]

lemma neg (hx : ReadAt s x r) : ReadAt s (-x) (-r) :=
  ⟨hx.scale_pos, hx.modest.neg, by rw [neg_div, st_neg, hx.eq]⟩

lemma sub (hx : ReadAt s x r) (hy : ReadAt s y t) : ReadAt s (x - y) (r - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

lemma abs (hx : ReadAt s x r) : ReadAt s |x| |r| := by
  refine ⟨hx.scale_pos, hx.modest.abs, ?_⟩
  rw [← hx.eq, ← st_abs, abs_div, abs_of_pos hx.scale_pos]

variable {ι : Type*} {t : Finset ι} {f : ι → R} {g : ι → ℝ}

lemma sup' (ht : t.Nonempty) (h : ∀ i ∈ t, ReadAt s (f i) (g i)) :
    ReadAt s (t.sup' ht f) (t.sup' ht g) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' ht f
  have he' : t.sup' ht g = g i := by
    refine le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' _ hi)
    exact fun j hj => (h j hj).mono (h i hi) (he ▸ Finset.le_sup' _ hj)
  rw [he, he']
  exact h i hi

lemma sum (hs : 0 < s) (h : ∀ i ∈ t, ReadAt s (f i) (g i)) :
    ReadAt s (∑ i ∈ t, f i) (∑ i ∈ t, g i) := by
  refine ⟨hs, Modest.sum (fun i hi => (h i hi).modest), ?_⟩
  rw [Finset.sum_div, Limited.st_sum (fun i hi => (h i hi).modest.limited_div)]
  exact Finset.sum_congr rfl (fun i hi => (h i hi).eq)

end ReadAt

end OAI.NumberTheory.EffectiveVojta.Transfer
