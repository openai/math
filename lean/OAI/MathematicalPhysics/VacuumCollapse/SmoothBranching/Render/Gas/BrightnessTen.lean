module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Brightness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Packed gas stress -/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory EAlg

/-- Kernel on packed tensors; on output use dual coordinates (contravariant). -/
def kernelTen (G : Ten ℝ) (p : V 3) : Ten ℝ :=
  dualTen (kernel (mat G) p)

def stressTen (G : Ten ℝ) (U : V 3 → ℝ) : Ten ℝ :=
  ∫ p, U p • kernelTen G p

theorem isSymm_bare (G : Mat 4 4) (p : V 3) : (bare G p).IsSymm := by
  rw [bare, Matrix.IsSymm, transpose_smul, transpose_vecMulVec]

theorem isSymm_kernel (G : Mat 4 4) (p : V 3) : (kernel G p).IsSymm :=
  (isSymm_bare G p).smul _

theorem dualMat_kernelTen (G : Ten ℝ) (p : V 3) :
    dualMat (kernelTen G p) = kernel (mat G) p :=
  dualMat_dualTen_of_isSymm (isSymm_kernel _ _)

theorem kernelTen_support {G : Ten ℝ} {p : V 3} (h : kernelTen G p ≠ 0) :
    rad p ∈ Ioo (1/2) (3/2) :=
  kernel_support (G := mat G) fun he => h (by rw [kernelTen, he, map_zero])

private theorem dualMat_integral (f : V 3 → Ten ℝ) :
    dualMat (∫ p, f p) = ∫ p, dualMat (f p) := by
  by_cases h : Integrable f
  · exact (dualMat.integral_comp_comm h).symm
  · have h' : ¬ Integrable (fun p => dualMat (f p)) :=
      fun hs => h (by simpa only [Function.comp_def, dualTen_dualMat] using
        dualTen.integrable_comp hs)
    rw [integral_undef h, integral_undef h', map_zero]

theorem dualMat_stressTen (G : Ten ℝ) (U : V 3 → ℝ) :
    dualMat (stressTen G U) = stress (mat G) U := by
  simp only [stressTen, stress, dualMat_integral, map_smul, dualMat_kernelTen]

theorem stressTen_eq (G : Ten ℝ) (U : V 3 → ℝ) :
    stressTen G U = dualTen (stress (mat G) U) := by
  rw [← dualMat_stressTen, dualTen_dualMat]

theorem kernelTen_dot (G : Ten ℝ) (p : V 3) (h : Ten ℝ) :
    kernelTen G p ⬝ᵥ h = (mask (rad p) / (mass * rad p^4)) *
      (-aff (mat G) p) * bil (mat h) (tang (mat G) p) (tang (mat G) p) := by
  rw [kernelTen, dualTen_dot, bil, kernel, bare, smul_smul, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, mat_apply]
  ring

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas
