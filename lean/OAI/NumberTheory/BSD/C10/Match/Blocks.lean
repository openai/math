module
public import OAI.NumberTheory.BSD.C11.B.Patch

/-!
# Scalar bounds on block forms and means for a schedule
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD

open scoped Quaternion Matrix

namespace QHerm

variable {ν ι κ : Type*} [DecidableEq ι] (e : ν ≃ ι × κ)

theorem blocks_zero : blocks e (fun _ => (0 : QHerm κ)) = 0 :=
  map_zero (blocksLinear e)

theorem blocks_one [DecidableEq ν] [DecidableEq κ] :
    blocks e (fun _ => (1 : QHerm κ)) = 1 := by
  ext x y : 2
  obtain ⟨⟨i,u⟩, rfl⟩ := e.symm.surjective x
  obtain ⟨⟨j,v⟩, rfl⟩ := e.symm.surjective y
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem blocks_scalar [DecidableEq ν] [DecidableEq κ] (a : ℝ) :
    blocks e (fun _ => a • (1 : QHerm κ)) = a • 1 := by
  change blocks e (a • fun _ => (1 : QHerm κ)) = _
  simpa only [blocksLinear_apply, blocks_one] using
    (blocksLinear e).map_smul a (fun _ => (1 : QHerm κ))

variable [Fintype ν] [Fintype ι] [Fintype κ] {A B : ι → QHerm κ}

theorem blocks_mono (h : ∀ i, A i ≤ B i) :
    blocks e A ≤ blocks e B := by
  intro x
  rw [eval_blocks, eval_blocks]
  exact Finset.sum_le_sum fun i _ => h i _

theorem blocks_nonneg (h : ∀ i, 0 ≤ A i) : 0 ≤ blocks e A := by
  rw [← blocks_zero e]; exact blocks_mono _ h

theorem blocks_le_scalar [DecidableEq ν] [DecidableEq κ] {a : ℝ} (h : ∀ i, A i ≤ a • 1) :
    blocks e A ≤ a • 1 := by
  rw [← blocks_scalar e]; exact blocks_mono _ h
end QHerm

namespace C10.Schedule
open QHerm

variable {pos row axis idx : Type} [Fintype pos] [Fintype axis] [Fintype idx]
  [DecidableEq pos] [DecidableEq idx]
  (S : Schedule pos row) {q : QHerm Bool} (e : axis ≃ idx × pos × Bool) {a : ℝ}

theorem mu_nonneg (h : 0 ≤ q) (r : row) :
    0 ≤ S.mu q r :=
  blocks_nonneg _ fun _ => h

theorem mu_le (h : q ≤ a • 1) (r : row) :
    S.mu q r ≤ a • 1 :=
  blocks_le_scalar _ fun _ => h

theorem center_nonneg (h : 0 ≤ q) : 0 ≤ S.center q :=
  Finset.sum_nonneg fun r _ => smul_nonneg (S.wt.weight_nonneg _) (S.mu_nonneg h r)

theorem center_le (h : q ≤ a • 1) : S.center q ≤ a • 1 := by
  rw [← S.wt.avg_const (a • (1 : QHerm _))]
  exact Finset.sum_le_sum fun r _ =>
    smul_le_smul_of_nonneg_left (S.mu_le h r) (S.wt.weight_nonneg _)

theorem wordMu_nonneg (h : 0 ≤ q) (α : idx → row) :
    0 ≤ S.wordMu q e α :=
  blocks_nonneg _ fun _ => S.mu_nonneg h _

theorem wordMu_le [DecidableEq axis] (h : q ≤ a • 1) (α : idx → row) :
    S.wordMu q e α ≤ a • 1 :=
  blocks_le_scalar _ fun _ => S.mu_le h _

theorem wordCenter_nonneg (h : 0 ≤ q) :
    0 ≤ S.wordCenter q e :=
  blocks_nonneg _ fun _ => S.center_nonneg h

theorem wordCenter_le [DecidableEq axis] (h : q ≤ a • 1) :
    S.wordCenter q e ≤ a • 1 :=
  blocks_le_scalar _ fun _ => S.center_le h

end C10.Schedule

end OAI.NumberTheory.BSD
