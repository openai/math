module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Shell

/-!
# Ambient radial extension of shell fields and quaternion axes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Quaternion

/-- Quaternion coordinates in ℝ⁴. -/
def quatCoord : ℍ[ℝ] ≃L[ℝ] X 4 :=
  (show ℍ[ℝ] ≃ₗ[ℝ] X 4 from
    QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).toContinuousLinearEquiv

instance : Axes ℍ[ℝ] (Fin 4) where
  vec i := quatCoord.symm (axis (X 4) i)
  coord i := (Axes.coord i).comp quatCoord.toContinuousLinearMap
  ext h := quatCoord.injective (Axes.ext h)
  self i := by
    change Axes.coord i (quatCoord (quatCoord.symm _)) = 1
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Axes.self i
  ne {i j} h := by
    change Axes.coord i (quatCoord (quatCoord.symm _)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Axes.ne h

/-- Normalize ambient shell point radially. -/
def rad (x : Shell) : Shell := (x.1, ‖x.2‖⁻¹ • x.2)

/-- Ambient extension cast with radial projection. -/
def radial {E : Type*} (v : Shell → E) : Shell → E := v ∘ rad

/-- Global homogeneity in quaternion radius. -/
def Radial {E : Type*} (v : Shell → E) : Prop := radial v = v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
