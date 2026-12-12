module

public import OAI.Analysis.RealGerm

/-!
# Weighted evaluation along an ultrafilter

A scale weights each term of a real family before applying `trim` to its germ.
The resulting evaluation preserves sums and order.
-/

@[expose] public section
noncomputable section

namespace OAI.Analysis

open Filter Topology

/-- The ultrafilter and scale factor (e.g. 1/log k) for measuring lengths,
defects and squared distances. -/
structure Scale (ι : Type*) where
  U : Ultrafilter ι
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace Scale

variable {ι : Type*} (s : Scale ι)

/-- Take the weighted quantity; trim infinitesimals. -/
def eval (f : ι → ℝ) : RealGerm s.U := trim _ fun i => s.weight i * f i

variable (f g : ι → ℝ) (c : ℝ)

@[simp]
theorem eval_zero : s.eval (fun _ => 0) = 0 := by simp [eval]

theorem eval_add :
    s.eval (fun i => f i + g i) = s.eval f + s.eval g := by
  simp [eval, mul_add, trim_add]

theorem eval_neg :
    s.eval (fun i => -f i) = -s.eval f := by
  simp [eval, trim_neg]

theorem eval_sub :
    s.eval (fun i => f i - g i) = s.eval f - s.eval g := by
  simp [eval, mul_sub, trim_sub]

theorem eval_const_mul :
    s.eval (fun i => c * f i) = algebraMap ℝ _ c * s.eval f := by
  unfold eval
  rw [← trim_const_mul]
  simp [mul_left_comm]

theorem eval_mul_const :
    s.eval (fun i => f i * c) = s.eval f * algebraMap ℝ _ c := by
  simp [eval, ← mul_assoc, trim_mul_const]

theorem eval_div_const :
    s.eval (fun i => f i / c) = s.eval f / algebraMap ℝ _ c := by
  simp [div_eq_mul_inv, eval_mul_const]

theorem eval_abs :
    s.eval (fun i => |f i|) = |s.eval f| := by
  unfold eval
  rw [← trim_abs]
  simp [abs_mul, abs_of_nonneg, s.nonneg]

theorem eval_max :
    s.eval (fun i => max (f i) (g i)) = max (s.eval f) (s.eval g) := by
  unfold eval
  rw [← trim_max]
  congr 1
  ext i
  rw [mul_max_of_nonneg _ _ (s.nonneg i)]

variable {f g}

theorem eval_mono (h : ∀ᶠ i in s.U, f i ≤ g i) : s.eval f ≤ s.eval g :=
  trim_mono (h.mono fun i hi => mul_le_mul_of_nonneg_left hi (s.nonneg i))

theorem eval_nonneg (h : ∀ᶠ i in s.U, 0 ≤ f i) : 0 ≤ s.eval f :=
  trim_nonneg (h.mono fun i hi => mul_nonneg (s.nonneg i) hi)

theorem eval_congr (h : ∀ᶠ i in s.U, f i = g i) : s.eval f = s.eval g :=
  trim_congr (h.mono fun i hi => congrArg (s.weight i * ·) hi)

theorem eval_tendsto_iff {x : ℝ} :
    s.eval f = algebraMap ℝ _ x ↔ Tendsto (fun i => s.weight i * f i) s.U (𝓝 x) :=
  trim_tendsto_iff

theorem eval_eq_zero_iff :
    s.eval f = 0 ↔ Tendsto (fun i => s.weight i * f i) s.U (𝓝 0) :=
  trim_eq_zero_iff
