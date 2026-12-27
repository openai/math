module
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Isolated metric coordinate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
open Matrix Filter
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An isolated unitary coordinate in the frame. -/
structure Isolated (i : ι) (g : Matrix ι ι ℂ) : Prop where
  diag : ‖g i i‖ = 1
  row : ∀ j, j ≠ i → g i j = 0
  col : ∀ j, j ≠ i → g j i = 0

namespace Isolated

variable {g : Matrix ι ι ℂ} {i : ι}

lemma row_norm (h : Isolated i g) :
    ‖gᵀ *ᵥ Pi.single i (1:ℂ)‖ = 1 := by
  have : gᵀ *ᵥ Pi.single i (1:ℂ) = Pi.single i (g i i) := by
    ext j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj,h.row _ hj]
  rw [this,Pi.norm_single,h.diag]

lemma col_norm (h : Isolated i g) (hg : IsUnit g.det) (x : ℂ) :
    ‖g⁻¹ *ᵥ Pi.single i x‖ = ‖x‖ := by
  have hn : g i i ≠ 0 := norm_ne_zero_iff.mp (by rw [h.diag]; exact one_ne_zero)
  have : g *ᵥ Pi.single i (x / g i i) = Pi.single i x := by
    ext j
    by_cases hj : j = i
    · simp [hj]
      field_simp
    · simp [hj,h.col _ hj]
  rw [← this,mulVec_mulVec,nonsing_inv_mul _ hg,one_mulVec,
    Pi.norm_single,norm_div,h.diag,div_one]

end Isolated

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend
