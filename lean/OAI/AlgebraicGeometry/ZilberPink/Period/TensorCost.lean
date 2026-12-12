module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Flags
public import Mathlib.Analysis.Matrix.Normed
import OAI.NumberTheory.Transcendence.Groups.Hodge.TensorWeightBounds

/-!
# Tensor costs

We record stock and cost estimates, including growth for tensor expressions.
Matrix bounds are entrywise.
This follows Groups.Hodge.TensorWeightBounds for weights.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds Matrix

open scoped Matrix.Norms.Elementwise Kronecker

lemma cost_pos (e : TensorExpr) : 0 < cost e := by
  induction e <;> rw [cost] <;> omega

lemma cost_le_stock (e : TensorExpr) : cost e ≤ stock e := by
  induction e <;> rw [cost, stock] <;> omega

lemma stock_pos (e : TensorExpr) : 0 < stock e :=
  (cost_pos e).trans_le (cost_le_stock e)

variable {n : Type} [Fintype n] [DecidableEq n]

lemma wt_x (a : n → ℤ) : wt .x a = a := rfl
lemma wt_one (a : n → ℤ) : wt .one a = 0 := rfl
lemma wt_plus (a : n → ℤ) (e f : TensorExpr) :
    wt (.plus e f) a = Sum.elim (wt e a) (wt f a) := rfl
lemma wt_tens (a : n → ℤ) (e f : TensorExpr) :
    wt (.tens e f) a = fun i => wt e a i.1 + wt f a i.2 := rfl
lemma wt_dual (a : n → ℤ) (e : TensorExpr) : wt (.dual e) a = -wt e a := rfl

lemma inScale_wt {a : n → ℤ} {N : ℕ} (h : FlagInterpolation.InScale N a) (e : TensorExpr) :
    FlagInterpolation.InScale (cost e * N) (wt e a) := by
  have hw : OAI.NumberTheory.Transcendence.Groups.TensorExpr.tensorLength e ≤ cost e := by
    induction e <;> rw [OAI.NumberTheory.Transcendence.Groups.TensorExpr.tensorLength, cost] <;> omega
  have eqWeight (t : TensorExpr) (k : t.idx n) :
      wt t a k = ClassNumber.weight t k a := by
    induction t with
    | x | one => rfl
    | plus e f ih jh =>
      cases k with
      | inl i => exact ih i
      | inr j => exact jh j
    | tens e f ih jh => exact congrArg₂ (· + ·) (ih k.1) (jh k.2)
    | dual e ih => exact congrArg Neg.neg (ih k)
  intro i
  have : (ClassNumber.weight e i a).natAbs ≤ cost e * N :=
    (OAI.NumberTheory.Transcendence.Groups.natAbs_tensorWeight_le_tensorLength (w := a) (W := N)
      (fun j => by have := h j; omega) e i).trans (Nat.mul_le_mul_right _ hw)
  rw [eqWeight]
  omega

variable {r : Type} [Fintype r] [DecidableEq r]
variable {K : Type} [NormedField K]

/-- Two-sided norm. -/
@[expose] def biSize (g : GL n K) : ℝ := max ‖g.val‖ ‖g⁻¹.val‖

lemma norm_le_biSize (g : GL n K) : ‖g.val‖ ≤ biSize g := le_max_left ..
lemma norm_inv_le_biSize (g : GL n K) : ‖g⁻¹.val‖ ≤ biSize g := le_max_right ..
lemma biSize_nonneg (g : GL n K) : 0 ≤ biSize g :=
  (norm_nonneg _).trans (norm_le_biSize g)

lemma biSize_inv (g : GL n K) : biSize (g⁻¹) = biSize g := by rw [biSize, biSize, inv_inv, max_comm]

lemma biSize_one_le : biSize (1 : GL n K) ≤ 1 := by
  rw [biSize, inv_one, max_self, Units.val_one]
  refine (Matrix.norm_le_iff zero_le_one).mpr ?_
  intro i j
  rw [one_apply]
  split <;> simp

omit [DecidableEq n] [DecidableEq r] in
lemma norm_pair_le {t : ℝ} {A : Matrix n n K} {B : Matrix r r K}
    (a : ‖A‖ ≤ t) (b : ‖B‖ ≤ t) :
    ‖fromBlocks A 0 0 B‖ ≤ t := by
  have ht := (norm_nonneg _).trans a
  rw [Matrix.norm_le_iff ht] at *
  rintro (i|i) (j|j)
  · exact a i j
  · simpa using ht
  · simpa using ht
  · exact b i j

lemma biSize_sum_le {g : GL n K} {h : GL r K} {t : ℝ}
    (a : biSize g ≤ t) (b : biSize h ≤ t) :
    biSize (glSum (g,h)) ≤ t := by
  rw [biSize, max_le_iff] at *
  exact ⟨norm_pair_le a.1 b.1, norm_pair_le a.2 b.2⟩

lemma biSize_dual (g : GL n K) : biSize (glDual g) = biSize g := by
  rw [biSize, biSize, glDual_val, glDual_inv_val, norm_transpose, norm_transpose, max_comm]

omit [DecidableEq n] [DecidableEq r] in
lemma norm_tensor_le {s t : ℝ} {A : Matrix n n K} {B : Matrix r r K}
    (a : ‖A‖ ≤ s) (b : ‖B‖ ≤ t) :
    ‖A ⊗ₖ B‖ ≤ s*t := by
  have hs := (norm_nonneg _).trans a
  have ht := (norm_nonneg _).trans b
  refine (Matrix.norm_le_iff (mul_nonneg hs ht)).mpr fun i j =>
    (norm_mul_le ..).trans (mul_le_mul ((Matrix.norm_le_iff hs).mp a i.1 j.1)
      ((Matrix.norm_le_iff ht).mp b i.2 j.2) (norm_nonneg _) hs)

lemma biSize_tensor_le {g : GL n K} {h : GL r K} {s t : ℝ}
    (a : biSize g ≤ s) (b : biSize h ≤ t) :
    biSize (glTens (g,h)) ≤ s*t := by
  rw [biSize, max_le_iff] at *
  exact ⟨norm_tensor_le a.1 b.1, norm_tensor_le a.2 b.2⟩

lemma biSize_eval_le {t : ℝ} (ht : 1 ≤ t) {g : GL n K} (hg : biSize g ≤ t)
    (e : TensorExpr) :
    biSize (e.eval g) ≤ t ^ cost e := by
  induction e with
  | x => rw [cost, pow_one]; exact hg
  | one => rw [cost, pow_one]; exact biSize_one_le.trans ht
  | plus e f ih jh =>
    rw [TensorExpr.eval_plus, cost]
    exact biSize_sum_le (ih.trans (pow_le_pow_right₀ ht (le_max_left ..)))
      (jh.trans (pow_le_pow_right₀ ht (le_max_right ..)))
  | tens _ _ ih jh =>
    rw [TensorExpr.eval_tens, cost, pow_add]
    exact biSize_tensor_le ih jh
  | dual _ ih =>
    rw [TensorExpr.eval_dual, biSize_dual, cost]
    exact ih

end OAI.AlgebraicGeometry.ZilberPink.Period
