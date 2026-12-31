module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Arc-distance and a unit grid on the long time circle

The elementary geometry for time-localization (as in ADS Y setup
“action on the time line”). Our long time is periodic; rather than
moving intervals, we use translates on a grid with spacing ≈ 1.
This file has basic tools shared with spacetime cylinder charts.

* `arc s t`: shorter arc length (circle metric on representatives)
* `Pane`: indices for windows
* `mark`: their centers
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section

noncomputable section

open Period

section
variable [Period]

/-- Representative in the centered half-open interval. -/
def fold (t : ℝ) : ℝ := toIcoMod len_pos (-(len / 2)) t

theorem fold_periodic : Function.Periodic fold len := toIcoMod_periodic _ _

theorem fold_add_zsmul (t : ℝ) (n : ℤ) : fold (t + n • len) = fold t :=
  toIcoMod_add_zsmul ..

theorem fold_mem (t : ℝ) : fold t ∈ Set.Ico (-(len / 2)) (len / 2) := by
  obtain ⟨h, j⟩ := toIcoMod_mem_Ico len_pos (-(len / 2)) t
  exact ⟨h, j.trans_eq (by ring)⟩

theorem fold_bound (t : ℝ) : |fold t| ≤ len / 2 :=
  abs_le.mpr ⟨(fold_mem t).1, (fold_mem t).2.le⟩

theorem fold_self {t : ℝ} (h : |t| < len / 2) : fold t = t := by
  rw [abs_lt] at h
  rw [fold, toIcoMod_eq_self]
  exact ⟨h.1.le, by linarith only [h.2]⟩

theorem abs_fold_le (t : ℝ) : |fold t| ≤ |t| := by
  rcases lt_or_ge |t| (len / 2) with h | h
  · exact (congrArg _ (fold_self h)).le
  · exact (fold_bound t).trans h

@[simp] theorem fold_zero : fold 0 = 0 :=
  fold_self (by rw [abs_zero]; exact half_pos len_pos)

@[simp] theorem fold_fold (t : ℝ) : fold (fold t) = fold t := toIcoMod_toIcoMod ..

theorem exists_fold (t : ℝ) : ∃ n : ℤ, fold t = t + n • len :=
  ⟨- toIcoDiv len_pos (-(len / 2)) t, by rw [neg_smul, ← sub_eq_add_neg, self_sub_toIcoDiv_zsmul]; rfl⟩

theorem periodic_fold {α : Type*} {f : ℝ → α} (h : Function.Periodic f len) (t : ℝ) :
    f (fold t) = f t := by
  obtain ⟨n, e⟩ := exists_fold t
  rw [e]
  exact h.zsmul n t

theorem fold_fold_add (s t : ℝ) : fold (fold s + t) = fold (s + t) :=
  periodic_fold (f := fun u => fold (u + t))
    (fun u => by dsimp only; rw [add_right_comm]; exact fold_periodic _) s

theorem fold_add_fold (s t : ℝ) : fold (s + fold t) = fold (s + t) := by
  rw [add_comm, fold_fold_add, add_comm]

theorem abs_fold_add_le (s t : ℝ) : |fold (s + t)| ≤ |fold s| + |fold t| := by
  rw [← fold_fold_add, ← fold_add_fold]
  exact (abs_fold_le _).trans (abs_add_le ..)

theorem abs_fold_neg (t : ℝ) : |fold (-t)| = |fold t| := by
  have h (s : ℝ) : |fold (-s)| ≤ |fold s| := by
    obtain ⟨n, e⟩ := exists_fold s
    calc
      |fold (-s)| = |fold (-fold s)| := by rw [e, neg_add, ← neg_smul, fold_add_zsmul]
      _ ≤ _ := (abs_fold_le _).trans (abs_neg _).le
  exact le_antisymm (h _) (by simpa only [neg_neg] using h (-t))

/-- Circular arc metric, on representatives. -/
def arc (s t : ℝ) : ℝ := |fold (s - t)|

theorem arc_nonneg (s t : ℝ) : 0 ≤ arc s t := abs_nonneg _
theorem arc_bound (s t : ℝ) : arc s t ≤ len / 2 := fold_bound _
theorem arc_le (s t : ℝ) : arc s t ≤ |s - t| := abs_fold_le _

@[simp] theorem arc_self (t : ℝ) : arc t t = 0 := by
  rw [arc, sub_self, fold_zero, abs_zero]

theorem arc_comm (s t : ℝ) : arc s t = arc t s := by
  rw [arc, ← abs_fold_neg, neg_sub, arc]

theorem arc_triangle (r s t : ℝ) : arc r t ≤ arc r s + arc s t := by
  rw [arc, ← sub_add_sub_cancel r s t]
  exact abs_fold_add_le ..

theorem arc_periodic_left (t : ℝ) : Function.Periodic (arc · t) len :=
  fun s => by dsimp only; rw [arc, add_sub_right_comm, fold_periodic (s - t), arc]

theorem arc_periodic_right (s : ℝ) : Function.Periodic (arc s) len :=
  fun t => (arc_comm ..).trans ((arc_periodic_left s t).trans (arc_comm ..))

@[simp] theorem arc_fold_left (s t : ℝ) : arc (fold s) t = arc s t :=
  periodic_fold (arc_periodic_left _) _

@[simp] theorem arc_fold_right (s t : ℝ) : arc s (fold t) = arc s t :=
  periodic_fold (arc_periodic_right _) _

theorem arc_sub_arc_le (r s t : ℝ) : |arc r t - arc s t| ≤ arc r s :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (arc_triangle ..),
     sub_le_iff_le_add.mpr (by rw [arc_comm r s]; exact arc_triangle ..)⟩

/-- Unit-strength grid count. -/
def paneCount : ℕ := ⌈len⌉₊

instance : NeZero paneCount := ⟨(Nat.ceil_pos.mpr len_pos).ne'⟩

/-- Window index on the grid. -/
abbrev Pane := Fin paneCount

/-- Spacing of adjacent marks. -/
def paneStep : ℝ := len / paneCount

/-- Center of a window, folded. -/
def mark (i : Pane) : ℝ := fold (paneStep * i.val)

theorem paneCount_pos : (0 : ℝ) < paneCount := Nat.cast_pos.mpr (NeZero.pos _)

theorem paneStep_pos : 0 < paneStep := div_pos len_pos paneCount_pos

theorem paneStep_le : paneStep ≤ 1 := (div_le_one paneCount_pos).mpr (Nat.le_ceil _)

theorem paneStep_mul : paneStep * paneCount = len :=
  div_mul_cancel₀ _ paneCount_pos.ne'

@[simp] theorem fold_mark (i : Pane) : fold (mark i) = mark i := fold_fold _

theorem mark_bound (i : Pane) : |mark i| ≤ len / 2 := fold_bound _

@[simp] theorem mark_zero : mark 0 = 0 := by simp [mark]

theorem four_le_len : 4 ≤ len := by
  unfold len
  exact le_trans (by norm_num : (4:ℝ) ≤ 2*2*1)
    (mul_le_mul (mul_le_mul_of_nonneg_left Real.two_le_pi zero_le_two)
      valid zero_le_one (mul_nonneg zero_le_two Real.pi_pos.le))

theorem paneStep_ge : 1 / 2 ≤ paneStep := by
  refine (le_div_iff₀ paneCount_pos).mpr ?_
  have : (paneCount : ℝ) < len + 1 := Nat.ceil_lt_add_one len_pos.le
  linarith only [four_le_len, this]

end

/-! ## Grid bump

For compact localization. The squares give an exact partition of unity,
by telescoping on the cover.
-/

open scoped Real ContDiff Finset

def gridRamp (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - 1 / 4) * 2) * (π / 2)

def gridBump (t : ℝ) : ℝ := Real.sin (gridRamp (t + 1)) * Real.cos (gridRamp t)

/-- Compact unit window. -/
def window [Period] (i : Pane) (t : ℝ) : ℝ :=
  gridBump (fold (t - mark i) / paneStep)

/-- Unit-tile partition function. -/
def tileFn [Period] (i : Pane) (t : ℝ) : ℝ := window i t ^ 2

theorem window_periodic [Period] (i : Pane) : Function.Periodic (window i) len := by
  intro t
  rw [window, add_sub_right_comm, fold_periodic (t - mark i)]
  rfl

theorem gridBump_zero {t : ℝ} (h : 3 / 4 ≤ |t|) : gridBump t = 0 := by
  rcases le_abs.mp h with h | h
  · have e : gridRamp t = π / 2 := by
      rw [gridRamp, Real.smoothTransition.one_of_one_le (by linarith only [h]), one_mul]
    rw [gridBump, e, Real.cos_pi_div_two, mul_zero]
  · rw [gridBump, gridRamp,
      Real.smoothTransition.zero_of_nonpos (by linarith only [h]),
      zero_mul, Real.sin_zero, zero_mul]

theorem window_zero [Period] {i : Pane} {t : ℝ} (h : 3 / 4 ≤ arc t (mark i)) :
    window i t = 0 := by
  refine gridBump_zero ?_
  rw [abs_div, abs_of_pos paneStep_pos]
  refine (le_div_iff₀ paneStep_pos).mpr (le_trans ?_ h)
  exact mul_le_of_le_one_right (by norm_num) paneStep_le

/-! ## Grid facts -/

/-- Further properties of the grid and its compact windows. -/
class PaneAPI : Prop where
  mark_sep [Period] {i j : Pane} (h : i ≠ j) : paneStep ≤ arc (mark i) (mark j)
  mark_near [Period] (t : ℝ) : ∃ i : Pane, arc t (mark i) ≤ paneStep / 2
  mark_count [Period] (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (#{i | arc t (mark i) ≤ r} : ℝ) ≤ 4 * r + 1
  sum_mark_decay : ∃ C : ℝ, ∀ [Period] (t : ℝ),
    ∑ i, ((1 + arc t (mark i)) ^ 2)⁻¹ ≤ C
  sum_tileFn [Period] (t : ℝ) : ∑ i : Pane, tileFn i t = 1
  window_nonneg [Period] (i : Pane) (t : ℝ) : 0 ≤ window i t
  window_smooth [Period] (i : Pane) : ContDiff ℝ ∞ (window i)
  window_est (k : ℕ) : ∃ C : ℝ, ∀ [Period] (i : Pane) (t : ℝ),
    |iteratedDeriv k (window i) t| ≤ C

export PaneAPI
  (mark_sep mark_near mark_count sum_mark_decay sum_tileFn window_nonneg window_smooth window_est)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
