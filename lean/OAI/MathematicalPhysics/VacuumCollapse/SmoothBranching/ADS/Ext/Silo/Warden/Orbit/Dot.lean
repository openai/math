module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit.OrbitReads

/-!
# Encoding scalar masks by matrices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open Ultra

open scoped Matrix Matrix.Norms.Elementwise

/-- Encoding by a multiple of identity. -/
def dot {R : Type} [Semiring R] (x : R) : Matrix (Fin 4) (Fin 4) R := x • 1

@[simp] theorem dot_zero_zero {R : Type} [Semiring R] (x : R) : dot x 0 0 = x := by simp [dot]

theorem rot_zero_zero (z : ℝ) (M : Mat 4 4) :
    (Ax.rotM z * M * (Ax.rotM z)ᵀ) 0 0 = M 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, Ax.rotM]

variable [Zoom]

theorem dot_reads {x : K} {y : Hy ℝ} (h : Reads x y) : Reads (dot x) (dot y) := by
  have one : Reads (1 : KMat 4 4) (fun [UIdx] => 1) := by
    intro i j
    by_cases e : i = j
    · simpa [Matrix.one_apply, e] using (Reads.one : Reads (1 : K) (fun [UIdx] => 1))
    · simpa [Matrix.one_apply, e] using (Reads.zero : Reads (0 : K) (fun [UIdx] => 0))
  exact h.smul one

theorem dot_axesK [AxK.Theory] {g : KV 4 → K} {m : K}
    (h : ∀ z, IntK (m * z / (2 * K.pi)) → ∀ x, g (AxK.rot z x) = g x) :
    AxesK m (fun x => dot (g x)) := by
  intro z hz x
  dsimp only
  rw [h z hz, dot, Matrix.mul_smul, mul_one, Matrix.smul_mul, AxK.transpose_rotM,
    ← AxK.rotM_add, add_neg_cancel, AxK.rotM_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Orbit
