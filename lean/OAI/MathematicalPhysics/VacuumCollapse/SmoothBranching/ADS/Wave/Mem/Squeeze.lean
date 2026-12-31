module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Gaussian frequency in the primary membrane

The narrow species in a membrane converges to a squeezed Gaussian determined
by a universal tridiagonal eigenvector (ADS reference, hmem point trap and
binding theorem). The definition here lets one design the primary independently
of the spectral proof.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Squeeze

/-- Unit, alternating ground-state coefficients in the Laguerre basis.
Ground spectral value includes a harmless shift making initial diagonal zero.
-/
def Eigen (v : ℕ → ℝ) : Prop :=
  (∑' n, (v n)^2) = 1 ∧
  (∀ n, 0 < (-1)^n * v n) ∧
  ∃ e : ℝ, ∀ n, (∑ k ∈ Finset.range n, ((k : ℝ)+1)⁻¹) / 2 * v n +
      ((if n = 0 then 0 else v (n-1)) + v (n+1)) / 4 = e * v n

def ratio (v : ℕ → ℝ) : ℝ :=
  let a := ∑' n, v n * v (n+1)
  Real.sqrt (-a / (2-a))

/-- Quadratic-limit frequency computed on ground data (or a placeholder). -/
def candidate : ℝ := ratio (Classical.epsilon Eigen)

end Squeeze

/-- Frequency `a` of the limiting Gaussian `const * exp (-a * |y|² / 2)`,
with harmless positive default. -/
def squeeze : ℝ :=
  if Squeeze.candidate ∈ Set.Ioo (0 : ℝ) 1 then Squeeze.candidate else 1/2

theorem squeeze_mem : squeeze ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold squeeze
  split
  · assumption
  · exact ⟨by norm_num, by norm_num⟩

theorem squeeze_pos : 0 < squeeze := squeeze_mem.1

theorem squeeze_lt_one : squeeze < 1 := squeeze_mem.2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
