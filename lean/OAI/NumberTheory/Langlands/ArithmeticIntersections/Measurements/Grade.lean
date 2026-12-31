module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import OAI.NumberTheory.Langlands.UnitBall

/-!
Natural-log valuation inequalities, for the grading of signals in Paper 1 Measurements.
This is similar to `Deep` (base a specified prime) elsewhere in the project.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

variable {A B : Type*} {r s : ℝ}

section Norm

variable [Norm A] [Norm B] {x : A}

/-- Valuation (negative natural log of norm) at least this grade. -/
def Grade (x : A) (r : ℝ) : Prop := ‖x‖ ≤ Real.exp (-r)

theorem Grade.norm_le (h : Grade x r) : ‖x‖ ≤ Real.exp (-r) := h

theorem Grade.of_norm_le {y : B} (h : Grade x r) (hle : ‖y‖ ≤ ‖x‖) :
    Grade y r := hle.trans h

theorem grade_zero_iff : Grade x 0 ↔ ‖x‖ ≤ 1 := by simp [Grade]

theorem Grade.mono (h : Grade x r) (hle : s ≤ r) : Grade x s :=
  h.norm_le.trans (Real.exp_le_exp.mpr (neg_le_neg hle))

theorem grade_of_lt (h : ∀ s < r, Grade x s) : Grade x r := by
  have hc : IsClosed {s | Grade x s} :=
    isClosed_le continuous_const (Real.continuous_exp.comp continuous_neg)
  apply (closure_minimal (s := Set.Iio r) (fun _ hs => h _ hs) hc)
  rw [closure_Iio]
  exact Set.self_mem_Iic

theorem exists_grade (x : A) : ∃ r, Grade x r := by
  refine ⟨-‖x‖, ?_⟩
  rw [Grade, neg_neg]
  exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

end Norm

section Add

variable [SeminormedAddCommGroup A] {x y z : A}

@[simp] theorem grade_zero : Grade (0 : A) r := by simp [Grade, Real.exp_nonneg]

@[simp] theorem grade_neg : Grade (-x) r ↔ Grade x r := by simp [Grade]

theorem Grade.neg (hx : Grade x r) : Grade (-x) r := grade_neg.mpr hx

theorem grade_symm : Grade (x - y) r ↔ Grade (y - x) r := by rw [← neg_sub, grade_neg]

theorem Grade.symm (h : Grade (x - y) r) : Grade (y - x) r := grade_symm.mp h

theorem isClosed_grade : IsClosed {x : A | Grade x r} :=
  isClosed_le continuous_norm continuous_const

theorem norm_eq_zero_of_grade (h : ∀ r, Grade x r) : ‖x‖ = 0 := by
  apply le_antisymm _ (norm_nonneg _)
  apply ge_of_tendsto Real.tendsto_exp_neg_atTop_nhds_zero
  exact Filter.Eventually.of_forall h

variable [IsUltrametricDist A]

theorem Grade.add (hx : Grade x r) (hy : Grade y r) : Grade (x + y) r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem Grade.sub (hx : Grade x r) (hy : Grade y r) : Grade (x - y) r := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Grade.trans (hxy : Grade (x - y) r) (hyz : Grade (y - z) r) : Grade (x - z) r := by
  rw [← sub_add_sub_cancel x y z]
  exact hxy.add hyz

theorem grade_sum {ι : Type*} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, Grade (f i) r) :
    Grade (∑ i ∈ s, f i) r := s.sum_induction f (Grade · r) (fun _ _ => Grade.add) grade_zero h

theorem isOpen_grade : IsOpen {x : A | Grade x r} := by
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨_, Real.exp_pos (-r), fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  change Grade y r
  rw [← sub_add_cancel y x]
  exact Grade.add hy.le hx

end Add

theorem eq_zero_of_grade [NormedAddCommGroup A] {x : A} (h : ∀ r, Grade x r) : x = 0 :=
  norm_eq_zero.mp (norm_eq_zero_of_grade h)

section Mul

variable [SeminormedRing A] {x y : A}

theorem Grade.mul (hx : Grade x r) (hy : Grade y s) : Grade (x * y) (r+s) := by
  rw [Grade, neg_add, Real.exp_add]
  exact (norm_mul_le x y).trans <|
    mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le

theorem grade_one [NormOneClass A] : Grade (1 : A) 0 := grade_zero_iff.mpr norm_one.le

theorem Grade.pow [NormOneClass A] (hx : Grade x r) (n : ℕ) :
    Grade (x ^ n) (n * r) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact grade_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact ih.mul hx

theorem grade_pow_iff [NormPowClass A] {n : ℕ} (hn : n ≠ 0) :
    Grade (x ^ n) (n * r) ↔ Grade x r := by
  rw [Grade, norm_pow_eq, ← mul_neg, Real.exp_nat_mul,
      pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le hn, Grade]

end Mul
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
