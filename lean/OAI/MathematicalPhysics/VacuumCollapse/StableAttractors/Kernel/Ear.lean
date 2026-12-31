module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Port
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcColumns

-- internal

/-!
# The rate as an operator

For [V] I, factored out of Zoom.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER Veil

/-- Reading weight, as a functional on packed tensors. -/
def ear (l : Pt) : Ten ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun h => -(Mat.bil (unpack h) l l) / (2 * l 0)
    map_add' := by
      intro h k
      rw [show unpack (h+k) = (unpack h : Mat 4) + (unpack k : Mat 4) from rfl, Mat.add_bil]
      ring
    map_smul' := by
      intro r h
      rw [show unpack (r • h) = r • (unpack h : Mat 4) from rfl, Mat.smul_bil]
      dsimp; ring
  }

lemma rate_eq (G φ q t) : rate G φ q t = ear (q.l G t) (φ (q.hit G t)) := rfl

lemma ear_reg {l : Pt} (h : l 0 ≠ 0) : CAt ⊤ ear l := /-impl-/ by
  have hr (u : Ten ℝ) : CAt ⊤ (fun l => ear l u) l := by
    change CAt ⊤ (fun l => -(Mat.bil (unpack u) l l) / (2*l 0)) l
    refine (CAt.bil contDiffAt_const contDiffAt_id contDiffAt_id).neg.div ?_
      (mul_ne_zero (by norm_num) h)
    fun_prop
  exact CAt.of_columns fun _ => hr _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel
