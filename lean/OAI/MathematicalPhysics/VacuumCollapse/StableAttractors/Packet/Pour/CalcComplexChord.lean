module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Complexifying a linear map on arrays

Elementary CLMs used for pulses (Eulerian fields, spatial profiles)
and complex-linear operators. We want `chord` to be a CLM itself as we
use symbol estimates through any number of derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour

set_option autoImplicit false

public section
noncomputable section

open scoped Accelerate

section

variable {ι : Type}

@[expose] def reCLM : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)

@[expose] def imCLM : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)

/-- Twice the real part, as a CLM. -/
@[expose] def pairCLM : (ι → ℂ) →L[ℝ] (ι → ℝ) :=
  (2 : ℝ) • reCLM

theorem split {f g : ι → ℂ} (hr : reCLM f = reCLM g) (hi : imCLM f = imCLM g) :
    f = g :=
  funext fun i => Complex.ext (congrFun hr i) (congrFun hi i)

end

section
variable {I J : Type} [Fintype I] [Fintype J]

/-- Complexification on the finite array spaces. -/
def chord : ((I → ℝ) →L[ℝ] (J → ℝ)) →L[ℝ] ((I → ℂ) →L[ℂ] (J → ℂ)) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun L => LinearMap.toContinuousLinearMap {
      toFun := fun v i => ⟨L (reCLM v) i, L (imCLM v) i⟩
      map_add' := by intro u v; rw [map_add, map_add, map_add, map_add]; rfl
      map_smul' := by
        intro a u
        have hr : reCLM (a • u) = a.re • reCLM u - a.im • imCLM u :=
          funext fun _ => Complex.mul_re ..
        have hi : imCLM (a • u) = a.re • imCLM u + a.im • reCLM u :=
          funext fun _ => Complex.mul_im ..
        rw [hr, hi, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        symm
        exact funext fun _ => Complex.ext (Complex.mul_re ..) (Complex.mul_im ..)
    }
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => rfl
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => funext fun _ =>
      (Complex.ext (Complex.smul_re ..) (Complex.smul_im ..)).symm
  }

theorem chord_apply (L : (I → ℝ) →L[ℝ] (J → ℝ)) (v : I → ℂ) :
    chord L v = fun j => ⟨L (reCLM v) j, L (imCLM v) j⟩ := by rfl

variable {L : (I → ℝ) →L[ℝ] (J → ℝ)} {v : I → ℂ}

theorem re_chord : reCLM (chord L v) = L (reCLM v) := by rfl

theorem im_chord : imCLM (chord L v) = L (imCLM v) := by rfl

theorem pair_chord : pairCLM (chord L v) = L (pairCLM v) :=
  (L.map_smul (2 : ℝ) (reCLM v)).symm

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Pour
