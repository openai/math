module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite lotteries

Indexing of mixtures in arguments for Paper 9.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

/-- A finite lottery (zero weights allowed). -/
structure Lottery where
  ι : Type
  [inst : Fintype ι]
  w : ι → ℝ
  nonneg (i) : 0 ≤ w i
  mass : ∑ i, w i = 1

attribute [instance] Lottery.inst

namespace Lottery

instance : CoeSort Lottery Type := ⟨ι⟩

variable (L M : Lottery)

instance : Nonempty L := by
  by_contra! h
  simpa using L.mass

/-- Weighted average. -/
def avg (f : L → ℝ) := ∑ i, L.w i * f i

theorem avg_congr {f g : L → ℝ} (h : ∀ i, f i = g i) : L.avg f = L.avg g := by
  rw [funext h]

@[simp] theorem avg_const (x : ℝ) : L.avg (fun _ => x) = x := by
  simp [avg, ← Finset.sum_mul, L.mass]

theorem avg_le {f g : L → ℝ} (h : ∀ i, f i ≤ g i) : L.avg f ≤ L.avg g :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (L.nonneg _)

theorem avg_nonneg {f : L → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ L.avg f :=
  (L.avg_const 0).symm.le.trans (L.avg_le h)

@[simp] theorem avg_add (f g : L → ℝ) :
    L.avg (fun i => f i + g i) = L.avg f + L.avg g := by
  simp [avg, mul_add, Finset.sum_add_distrib]

@[simp] theorem avg_sub (f g : L → ℝ) :
    L.avg (fun i => f i - g i) = L.avg f - L.avg g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem avg_neg (f : L → ℝ) :
    L.avg (fun i => -f i) = -L.avg f := by
  simp [avg]

@[simp] theorem avg_mul (f : L → ℝ) (x : ℝ) :
    L.avg (fun i => f i * x) = L.avg f * x := by
  simp [avg, Finset.sum_mul, mul_assoc]

@[simp] theorem avg_mul_left (x : ℝ) (f : L → ℝ) :
    L.avg (fun i => x * f i) = x * L.avg f := by
  simpa only [mul_comm x] using L.avg_mul f x

@[simp] theorem avg_div (f : L → ℝ) (x : ℝ) :
    L.avg (fun i => f i / x) = L.avg f / x := by
  simp [div_eq_mul_inv]

theorem avg_sum {ι : Type*} (s : Finset ι) (f : L → ι → ℝ) :
    L.avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, L.avg (fun i => f i j) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_comm (f : L → M → ℝ) :
    L.avg (fun i => M.avg (f i)) = M.avg (fun j => L.avg (fun i => f i j)) := by
  change L.avg (fun i => ∑ j, M.w j * f i j) = _
  rw [avg_sum]
  simp only [avg_mul_left]; rfl

/-- Independent lotteries. -/
@[instance_reducible] def prod : Lottery where
  ι := L × M
  w i := L.w i.1 * M.w i.2
  nonneg _ := mul_nonneg (L.nonneg _) (M.nonneg _)
  mass := by simp [Fintype.sum_prod_type, ← Finset.mul_sum, L.mass, M.mass]

@[simp] theorem prod_w (i : L.prod M) : (L.prod M).w i = L.w i.1 * M.w i.2 := rfl

theorem prod_avg (f : (L.prod M) → ℝ) :
    (L.prod M).avg f = L.avg (fun i => M.avg (fun j => f (i,j))) := by
  change ∑ i : L × M, L.w i.1 * M.w i.2 * f i = _
  simp [Fintype.sum_prod_type, avg, Finset.mul_sum, mul_assoc]

/-- Deterministic lottery. -/
@[instance_reducible] def unit : Lottery where
  ι := Unit
  w _ := 1
  nonneg _ := zero_le_one
  mass := by simp

@[simp] theorem unit_w (i) : unit.w i = 1 := rfl

@[simp] theorem unit_avg (f) : unit.avg f = f () :=
  unit.avg_const (f ())

end Lottery
end OAI.NumberTheory.Langlands.BlochKato
