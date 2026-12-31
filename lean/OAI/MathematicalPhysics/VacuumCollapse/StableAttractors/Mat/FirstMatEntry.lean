module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase

/-!
# Taking and inserting one matrix entry

Convenient for passing between estimates for matrices and scalar estimates.
Indices are pairs. In particular compatible with the `IX` convention for
quantizing matrix symbols on metric fields.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat

set_option autoImplicit false

variable {d e : ℕ}

def getCLM (p : Fin d × Fin e) : Mat d e →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj p.2 : X e →L[ℝ] ℝ).comp (.proj p.1)

def putCLM (p : Fin d × Fin e) : ℝ →L[ℝ] Mat d e :=
  (ContinuousLinearMap.single ℝ (fun _ => X e) p.1).comp
    (ContinuousLinearMap.single ℝ (fun _ => ℝ) p.2)

theorem sum_put_get (x : Mat d e) : ∑ p, putCLM p (getCLM p x) = x := by
  funext i j
  simp [putCLM, getCLM, Fintype.sum_prod_type, Pi.single_apply, ite_apply]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat
