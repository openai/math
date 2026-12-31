module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

/-!
# Additional Jacobian API

Determinant normalization to the matrix convention. A common tactic in
geometry uses a left inverse to prove that the Jacobian is invertible or to
compute the inverse. Only a germ of inverse is needed.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Filter Topology

variable {d e : ℕ}

theorem fderiv_det_eq (f : X d → X d) (x) :
    (fderiv ℝ f x).det = (jac f x).det :=
  (LinearMap.det_toMatrix' _).symm

theorem Mat.mm_eq_one_swap {A B : Mat d} (h : A.mm B = one d) : B.mm A = one d := by
  change B.toMatrix * A.toMatrix = 1
  exact mul_eq_one_comm.mp h

theorem jac_left_inv {G : X e → X d} {F : X d → X e} {x : X d}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x)
    (he : G ∘ F =ᶠ[𝓝 x] id) :
    (jac G (F x)).mm (jac F x) = Mat.one d := by
  rw [← jac_comp hG hF, jac_congr he, jac_id]

theorem jac_left_det {G F : X d → X d} {x : X d}
    (hG : DifferentiableAt ℝ G (F x)) (hF : DifferentiableAt ℝ F x)
    (he : G ∘ F =ᶠ[𝓝 x] id) : (jac F x).det ≠ 0 :=
  Mat.det_ne_of_left_inv (jac_left_inv hG hF he)

/-- Invariance of derivative for shifts by which the function changes by a constant. -/
theorem fderiv_of_shift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} {b : F} (h : ∀ y, f (y+a) = f y + b) (x : E) :
    fderiv ℝ f (x+a) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right, funext h, fderiv_add_const]

theorem jac_of_shift {f : X d → X e} {a : X d} {b : X e}
    (h : ∀ y, f (y+a) = f y + b) (x : X d) :
    jac f (x+a) = jac f x := by
  rw [jac_eq, jac_eq, fderiv_of_shift h]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
