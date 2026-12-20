module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-!
# Splitting matrices into color components

Given a color function `c : ι → C`, write `A.rowsOn (c ⁻¹' {a})`, `A.colsOn (c ⁻¹' {a})`
and (Hermitian) `A.onSet (c ⁻¹' {a})` for projections to the color-`a` components.
If the matrix respects colors then all three projections coincide.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM

open scoped Quaternion Classical

variable {ι κ γ C S : Type} [SetLike S ℍ]

namespace QMat

section
variable (A : QMat ι κ)

theorem sum_rowsOn [Fintype C] (c : ι → C) : ∑ a, A.rowsOn (c ⁻¹' {a}) = A := by
  refine ext fun i j => ?_
  simp [rowsOn_apply]

theorem sum_colsOn [Fintype C] (d : κ → C) : ∑ a, A.colsOn (d ⁻¹' {a}) = A := by
  refine ext fun i j => ?_
  simp [colsOn_apply]

theorem add_rowsOn_bool (c : ι → Bool) :
    A.rowsOn (c ⁻¹' {false}) + A.rowsOn (c ⁻¹' {true}) = A := by
  simpa only [Fintype.sum_bool, add_comm] using A.sum_rowsOn c

theorem add_colsOn_bool (d : κ → Bool) :
    A.colsOn (d ⁻¹' {false}) + A.colsOn (d ⁻¹' {true}) = A := by
  simpa only [Fintype.sum_bool, add_comm] using A.sum_colsOn d

theorem colored_const_right_iff_rowsOn (c : ι → C) (a : C) :
    A.Colored c (fun _ => a) ↔ A.rowsOn (c ⁻¹' {a}) = A := by
  rw [rowsOn_eq_self]
  exact ⟨fun h _ _ p => h.color p, fun h => ⟨fun _ _ p => h p, fun _ _ => trivial⟩⟩

theorem colored_const_left_iff_colsOn (d : κ → C) (a : C) :
    A.Colored (fun _ => a) d ↔ A.colsOn (d ⁻¹' {a}) = A := by
  rw [colsOn_eq_self]
  exact ⟨fun h _ _ p => (h.color p).symm, fun h => ⟨fun _ _ p => Eq.symm (h p), fun _ _ => trivial⟩⟩

theorem colored_rowsOn (c : ι → C) (a : C) :
    (A.rowsOn (c ⁻¹' {a})).Colored c (fun _ => a) :=
  (colored_const_right_iff_rowsOn ..).mpr (rowsOn_idem ..)

theorem colored_colsOn (d : κ → C) (a : C) :
    (A.colsOn (d ⁻¹' {a})).Colored (fun _ => a) d :=
  (colored_const_left_iff_colsOn ..).mpr (colsOn_idem ..)

end

variable {K : C → S} {c : ι → C} {d : κ → C} {e : γ → C} {A : QMat ι κ}

theorem Graded.rowsOn_eq_colsOn (h : A.Graded K c d) (s : Set C) :
    A.rowsOn (c ⁻¹' s) = A.colsOn (d ⁻¹' s) := by
  refine ext fun i j => ?_
  by_cases p : A i j = 0
  · simp [rowsOn_apply, colsOn_apply, p]
  · simp [rowsOn_apply, colsOn_apply, h.color p]

theorem colored_iff_masks :
    A.Colored c d ↔ ∀ a, A.rowsOn (c ⁻¹' {a}) = A.colsOn (d ⁻¹' {a}) := by
  refine ⟨fun h _ => h.rowsOn_eq_colsOn _, fun h => ⟨?_, fun _ _ => trivial⟩⟩
  intro i j p
  have p' : A.colsOn (d ⁻¹' {c i}) i j ≠ 0 := by
    rw [← h, rowsOn_ne_zero_iff]
    exact ⟨rfl, p⟩
  exact Eq.symm ((colsOn_ne_zero_iff ..).mp p').1

theorem Graded.rowsOn [ZeroMemClass S ℍ] (h : A.Graded K c d) (s : Set ι) :
    (A.rowsOn s).Graded K c d := by
  refine ⟨fun _ _ p => h.color ((rowsOn_ne_zero_iff ..).mp p).2, fun i j => ?_⟩
  rw [rowsOn_apply]
  split
  · exact h.mem i j
  · exact zero_mem _

theorem Graded.colsOn [ZeroMemClass S ℍ] (h : A.Graded K c d) (s : Set κ) :
    (A.colsOn s).Graded K c d := by
  refine ⟨fun _ _ p => h.color ((colsOn_ne_zero_iff ..).mp p).2, fun i j => ?_⟩
  rw [colsOn_apply]
  split
  · exact h.mem i j
  · exact zero_mem _

-- Moving a mask through a color-preserving matrix.
theorem Graded.rowsOn_mul_eq (h : A.Graded K c d) (B : QMat κ γ) (s : Set C) :
    (A * B).rowsOn (c ⁻¹' s) = A * B.rowsOn (d ⁻¹' s) := by
  rw [rowsOn_mul, h.rowsOn_eq_colsOn, mul_rowsOn]

theorem Graded.colsOn_mul_eq {B : QMat κ γ} (h : B.Graded K d e)
    (A : QMat ι κ) (s : Set C) :
    (A * B).colsOn (e ⁻¹' s) = A.colsOn (d ⁻¹' s) * B := by
  rw [colsOn_mul, ← h.rowsOn_eq_colsOn, mul_rowsOn]

theorem Graded.rowsOn_mul_eq_both (h : A.Graded K c d) (B : QMat κ γ) (s : Set C) :
    (A * B).rowsOn (c ⁻¹' s) = A.rowsOn (c ⁻¹' s) * B.rowsOn (d ⁻¹' s) := by
  rw [← rowsOn_mul, ← h.rowsOn_mul_eq, rowsOn_idem]

theorem Graded.colsOn_mul_eq_both {B : QMat κ γ} (h : B.Graded K d e)
    (A : QMat ι κ) (s : Set C) :
    (A * B).colsOn (e ⁻¹' s) = A.colsOn (d ⁻¹' s) * B.colsOn (e ⁻¹' s) := by
  rw [← colsOn_mul, ← h.colsOn_mul_eq, colsOn_idem]

theorem Graded.onSet_pull_eq (h : A.Graded K c d) (H : HMat ι) (s : Set C) :
    (H.pull A).onSet (d ⁻¹' s) = (H.onSet (c ⁻¹' s)).pull A := by
  rw [HMat.onSet_pull, HMat.pull_onSet, h.rowsOn_eq_colsOn]

theorem Graded.onSet_push_eq (h : A.Graded K c d) (H : HMat κ) (s : Set C) :
    (H.push A).onSet (c ⁻¹' s) = (H.onSet (d ⁻¹' s)).push A := by
  rw [HMat.onSet_push, HMat.push_onSet, h.rowsOn_eq_colsOn]

end QMat

namespace HMat

theorem colored_onSet (A : HMat ι) (c : ι → C) (a : C) :
    (A.onSet (c ⁻¹' {a})).Colored c := by
  refine ⟨?_, fun _ _ => trivial⟩
  intro i j p
  obtain ⟨hi : c i = a, hj : c j = a, -⟩ := (onSet_ne_zero_iff ..).mp p
  exact hi.trans hj.symm

namespace Graded

variable {K : C → S} {c : ι → C} {A : HMat ι}

theorem onSet [ZeroMemClass S ℍ] (h : A.Graded K c) (s : Set ι) :
    (A.onSet s).Graded K c :=
  (h.mat.rowsOn _).colsOn _

theorem onSet_eq_colsOn (h : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat = A.mat.colsOn (c ⁻¹' s) := by
  rw [mat_onSet, h.mat.rowsOn_eq_colsOn, QMat.colsOn_idem]

theorem onSet_eq_rowsOn (h : A.Graded K c) (s : Set C) :
    (A.onSet (c ⁻¹' s)).mat = A.mat.rowsOn (c ⁻¹' s) := by
  rw [h.onSet_eq_colsOn, h.mat.rowsOn_eq_colsOn]

theorem sum_onSet [Fintype C] (h : A.Graded K c) : ∑ a, A.onSet (c ⁻¹' {a}) = A := by
  apply ext
  simp only [mat_sum, h.onSet_eq_rowsOn]
  exact A.mat.sum_rowsOn _

theorem add_onSet_bool {K : Bool → S} {c : ι → Bool} (h : A.Graded K c) :
    A.onSet (c ⁻¹' {false}) + A.onSet (c ⁻¹' {true}) = A := by
  simpa only [Fintype.sum_bool, add_comm] using h.sum_onSet

theorem nonneg_iff_onSet [Finite C] (h : A.Graded K c) :
    0 ≤ A ↔ ∀ a, 0 ≤ A.onSet (c ⁻¹' {a}) := by
  refine ⟨fun h0 _ => onSet_nonneg _ h0, fun h0 => ?_⟩
  let := Fintype.ofFinite C
  rw [← h.sum_onSet]
  exact Finset.sum_nonneg fun a _ => h0 a

theorem onSet_add_onSet_compl (h : A.Graded K c) (s : Set C) :
    A.onSet (c ⁻¹' s) + A.onSet (c ⁻¹' sᶜ) = A := by
  apply ext
  rw [mat_add, h.onSet_eq_rowsOn, h.onSet_eq_rowsOn]
  exact A.mat.rowsOn_add_rowsOn_compl _

theorem onSet_le (h : A.Graded K c) (h0 : 0 ≤ A) (s : Set C) :
    A.onSet (c ⁻¹' s) ≤ A := by
  conv_rhs => rw [← h.onSet_add_onSet_compl s]
  exact le_add_of_nonneg_right (onSet_nonneg _ h0)

theorem quad_eq_sum [Fintype C] (h : A.Graded K c) (x : QCol ι) :
    A.quad x = ∑ a, A.quad (x.rowsOn (c ⁻¹' {a})) := by
  conv_lhs => rw [← h.sum_onSet]
  simp only [← quad_onSet]
  simp only [quad, mat_sum, QMat.mul_sum, QMat.sum_mul, QMat.tr_sum]

theorem posDefOn_iff_filter [Finite C] [DecidableEq C] (h : A.Graded K c) (u : Finset ι) :
    A.PosDefOn u ↔ ∀ a, A.PosDefOn (u.filter (fun i => c i = a)) := by
  refine ⟨fun hpos a x hx => hpos (hx.mono (Finset.filter_subset ..)), fun hpos x hx hne => ?_⟩
  have hs (a : C) : (x.rowsOn (c ⁻¹' {a})).Rows (u.filter (fun i => c i = a)) := by
    intro i j p
    obtain ⟨hi, p⟩ := (QMat.rowsOn_ne_zero_iff ..).mp p
    exact Finset.mem_filter.mpr ⟨hx p, hi⟩
  let := Fintype.ofFinite C
  rw [h.quad_eq_sum]
  apply Finset.sum_pos'
  · intro a _
    by_cases hz : x.rowsOn (c ⁻¹' {a}) = 0
    · simp [hz]
    · exact (hpos a (hs a) hz).le
  · obtain ⟨a, ha⟩ : ∃ a, x.rowsOn (c ⁻¹' {a}) ≠ 0 := by
      by_contra! hz
      exact hne (by rw [← x.sum_rowsOn c]; simp [hz])
    exact ⟨a, Finset.mem_univ _, hpos _ (hs _) ha⟩

end Graded

end HMat

end OAI.NumberTheory.BSD.RADCOM
