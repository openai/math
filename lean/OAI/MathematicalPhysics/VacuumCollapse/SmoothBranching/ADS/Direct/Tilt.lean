module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac

/-!
# A small patch with no Killing initial data

For the stationary-reference cap construction. We need only a
local patch: one can then use connectivity and the local
finite-type lemma in a larger patch. Used in the analogue of
the obstruction control step of ADc3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct

set_option autoImplicit false

@[expose] public section

open Constraint Set
open scoped Matrix.Norms.Elementwise

/-- Perturb the Euclidean seed in a ball, with central symmetry,
killing the local adjoint kernel. -/
class TiltAPI : Prop where
  exists_perturbation (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let U := (rad ⁻¹' Iio 3 : Set (V 3))
    let B := (rad ⁻¹' Iio 1 : Set (V 3))
    ∃ v : Data, Patch.Good U v ∧ (∀ x ∈ U, v.VacAt x) ∧ Patch.mirror v = v ∧
      PDE.CBall j U (v - Data.euclidean) ε ∧
      (∀ y, AdjKernel 0 v y B → EqOn y 0 B)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Direct
