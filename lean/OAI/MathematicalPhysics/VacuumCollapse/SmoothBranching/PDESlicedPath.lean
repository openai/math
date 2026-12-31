module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cutoff for sliced metrics

A global smooth path deforming a metric with spacelike slices into a standard
one. Useful for local-to-periodic extensions in Cauchy problems.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Real Matrix
open scoped ContDiff Matrix.Norms.Elementwise

variable {g : Mat 4 4} {t : ℝ}

/-- First stage: subtract in the time slot to make also the time vector timelike. -/
private def widen (t : ℝ) (g : Mat 4 4) : Mat 4 4 :=
  g - (smoothTransition (2 * t) * (1 + g 0 0 ^ 2)) •
    vecMulVec (Pi.single 0 1) (Pi.single 0 1)

/-- A smooth deformation on the whole matrix space; preserves `Sliced`.
Identity for nonpositive parameter, constant `eta` for parameter ≥ 1. -/
public def flatten (t : ℝ) (g : Mat 4 4) : Mat 4 4 :=
  (1 - smoothTransition (2 * t - 1)) • widen t g + smoothTransition (2 * t - 1) • eta 4

public lemma flatten_smooth : ContDiff ℝ ∞ (Function.uncurry flatten) := by
  unfold Function.uncurry flatten widen
  fun_prop

public lemma flatten_nonpos (h : t ≤ 0) (g : Mat 4 4) : flatten t g = g := by
  simp [flatten, widen, smoothTransition.zero_of_nonpos (show 2 * t ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith)]

public lemma flatten_one_le (h : 1 ≤ t) (g : Mat 4 4) : flatten t g = eta 4 := by
  simp [flatten, smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith)]

@[simp] public lemma flatten_zero (g : Mat 4 4) : flatten 0 g = g := flatten_nonpos le_rfl g
@[simp] public lemma flatten_one (g : Mat 4 4) : flatten 1 g = eta 4 := flatten_one_le le_rfl g

private lemma widen_symm (h : g.IsSymm) (t : ℝ) : (widen t g).IsSymm := by
  apply h.sub (IsSymm.smul _ _)
  exact transpose_vecMulVec _ _

public lemma flatten_symm (h : g.IsSymm) (t : ℝ) : (flatten t g).IsSymm :=
  ((widen_symm h _).smul _).add ((isSymm_eta _).smul _)

private lemma widen_sliced (h : Sliced g) (t : ℝ) : Sliced (widen t g) := by
  obtain ⟨u, hu⟩ := h.exists_neg
  apply sliced_of_pos (widen_symm h.isSymm t) (u := u)
  · rw [widen, sub_bil, smul_bil, bil_vecMulVec]
    exact sub_neg.mpr (hu.trans_le <| mul_nonneg
      (mul_nonneg (smoothTransition.nonneg _) (by positivity)) (mul_self_nonneg _))
  intro v hv hn
  rw [widen, sub_bil, smul_bil, bil_vecMulVec, single_one_dotProduct, hv, zero_mul, mul_zero,
    sub_zero]
  exact h.bil_pos hv hn

private lemma widen_time (g : Mat 4 4) (h : 1 ≤ 2 * t) : widen t g 0 0 < 0 := by
  simp only [widen, smoothTransition.one_of_one_le h, one_mul, Matrix.sub_apply,
    Matrix.smul_apply, vecMulVec_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  nlinarith only [sq_nonneg (g 0 0 - 1 / 2)]

private lemma blend_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    0 < (1 - smoothTransition s) * a + smoothTransition s * b := by
  rcases (smoothTransition.le_one s).eq_or_lt with h | h
  · simpa [h] using hb
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
    (mul_nonneg (smoothTransition.nonneg _) hb.le)

public lemma Sliced.flatten (h : Sliced g) (t : ℝ) : Sliced (flatten t g) := by
  have hw := widen_sliced h t
  rcases le_total (2 * t) 1 with ht | ht
  · simpa [SmoothBranching.flatten, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)] using hw
  apply sliced_of_pos (flatten_symm h.isSymm t) (u := Pi.single 0 1)
  · rw [SmoothBranching.flatten, add_bil, smul_bil, smul_bil, bil_single, bil_single, eta_zero, ← neg_pos,
      neg_add, ← mul_neg, ← mul_neg, neg_neg]
    exact blend_pos (neg_pos.mpr (widen_time g ht)) one_pos _
  intro v hv hn
  rw [SmoothBranching.flatten, add_bil, smul_bil, smul_bil]
  exact blend_pos (hw.bil_pos hv hn) ((sliced_eta _).bil_pos hv hn) _

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
