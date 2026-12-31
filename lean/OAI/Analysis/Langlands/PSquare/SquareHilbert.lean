module

public import OAI.Analysis.Langlands.PSquare
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import OAI.NumberTheory.Langlands.PTensor.Hilbert

/-!
# Trace on symmetric projective tensor square

`PSquare.trace` contracts against the inner product and witnesses the precise
norm on squares. Used to describe the kernel of the connecting homomorphism
in Paper 2. We also include a lemma about isometries.
-/

public section
noncomputable section

namespace OAI.Analysis.Langlands.PSquare

open NumberTheory.Langlands

open scoped RealInnerProductSpace

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Contraction against the real inner product. -/
def trace : PSquare ℝ E →L[ℝ] ℝ := lift (innerSL ℝ)

@[simp]
theorem trace_mul (x y : E) : trace (mul ℝ x y) = ⟪x, y⟫ :=
  lift_mul (innerSL ℝ) (fun _ _ => real_inner_comm ..) x y

@[simp]
theorem trace_sq (x : E) : trace (sq ℝ x) = ‖x‖ ^ 2 :=
  (trace_mul ..).trans (real_inner_self_eq_norm_sq _)

theorem norm_trace_le : ‖trace (E := E)‖ ≤ 1 := by
  apply (norm_lift_le _).trans
  exact (innerSL ℝ).opNorm_le_bound zero_le_one fun x => by rw [innerSL_apply_norm, one_mul]

theorem abs_trace_le (t : PSquare ℝ E) : |trace t| ≤ ‖t‖ :=
  (trace.le_of_opNorm_le norm_trace_le t).trans_eq (one_mul _)

@[simp]
theorem norm_sq (x : E) : ‖sq ℝ x‖ = ‖x‖ ^ 2 :=
  (norm_sq_le ℝ x).antisymm <| by rw [← trace_sq]; exact (le_abs_self _).trans (abs_trace_le _)

theorem trace_map_of_isometry (f : E →L[ℝ] F) (hf : Isometry f) (t : PSquare ℝ E) :
    trace (map f t) = trace t := by
  have he : trace.comp (map f) = trace := ext_sq fun x => by
    rw [ContinuousLinearMap.comp_apply, map_sq, trace_sq, trace_sq]
    rw [hf.norm_map_of_map_zero (map_zero f)]
  exact DFunLike.congr_fun he t

/-- An isometry into a space with inner product induces an isometry on completed
symmetric squares. -/
theorem isometry_map {𝕜 A B : Type*} [RCLike 𝕜] [SeminormedAddCommGroup A]
    [NormedSpace 𝕜 A] [SeminormedAddCommGroup B] [InnerProductSpace 𝕜 B]
    {f : A →L[𝕜] B} (hf : Isometry f) : Isometry (map f) :=
  AddMonoidHomClass.isometry_of_norm _ fun t => by
    rw [← norm_incl, incl_map,
        (PTensor.isometry_map hf hf).norm_map_of_map_zero (map_zero _), norm_incl]

end OAI.Analysis.Langlands.PSquare
