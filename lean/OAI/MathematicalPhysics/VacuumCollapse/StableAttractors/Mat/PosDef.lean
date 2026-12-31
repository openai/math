module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
import Mathlib.Algebra.QuadraticDiscriminant -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# A coercivity estimate

Used to convert weighted energy decay or geometry of rays into sup-norm estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef

set_option autoImplicit false

variable {n : ℕ} {G : Mat n}

/-- Inverse entries bound the cost to pass back from a quadratic norm. -/
public theorem norm_sq_le (h : G.PosDef) (x : X n) :
    ‖x‖^2 ≤ ‖G.inv‖ * G.bil x x := /-impl-/ by
  have nn := mul_nonneg (norm_nonneg G.inv) (h.nonneg x)
  rw [← Real.le_sqrt (norm_nonneg _) nn]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.le_sqrt (norm_nonneg _) nn, Real.norm_eq_abs, sq_abs]
  have hi := (le_abs_self _).trans ((norm_le_pi_norm (G.inv i) i).trans (norm_le_pi_norm G.inv i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (h.nonneg x))
  -- Cauchy with the dual basis vector
  have d : discrim (G.inv i i) (2*x i) (G.bil x x) ≤ 0 := by
    refine discrim_le_zero fun t => ?_
    have s := h.nonneg (t • G.inv.mv (axis _ i) + x)
    simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, smul_eq_mul] at s
    rw [h.isMetric.bil_inv_mv, h.isMetric.bil_inv_mv_left, h.isMetric.bil_inv_mv_right,
      bil_axis_axis, show axis (X n) i = Pi.single i 1 from rfl, single_dotProduct,
      dotProduct_single] at s
    linear_combination s
  unfold discrim at d
  linear_combination d / 4

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.PosDef
