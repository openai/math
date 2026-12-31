module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.Analysis.AsymptoticField.Piola

import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Length

/-!
# Algebra for rank-one shears
-/

open OAI.LinearAlgebra.CrossProduct
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RankOneShear

open Analysis.AsymptoticField Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Shear
variable {M : AsymptoticMatrix3}

lemma trace (h : Shear M) : M.trace = 0 := by
  obtain ⟨a, b, rfl, hz, -⟩ := h
  exact (Matrix.trace_vecMulVec a b).trans hz

lemma square (h : Shear M) : M * M = 0 := by
  obtain ⟨a, b, rfl, hz, -⟩ := h
  rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm, hz, zero_smul, Matrix.vecMulVec_zero]

lemma axial_kernel (h : Shear M) : M *ᵥ axial M = 0 := by
  obtain ⟨a, b, rfl, hz, -⟩ := h
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, axial_vecMulVec, dot_self_cross, zero_smul]

lemma adj (h : Shear M) : M.adjugate = 0 := by
  obtain ⟨a, b, rfl, hz, -⟩ := h
  ext
  rw [adjugate_entry]
  simp only [Matrix.vecMulVec_apply, Matrix.zero_apply]
  ring

lemma zero : Shear 0 := by
  refine ⟨0, 0, by simp, by simp, fun c hc => ?_⟩
  simpa using fixed_le.mpr (zero_le_one.trans hc.le)

open Matrix in
lemma dual (h : Shear M) : Shear (-Mᵀ) := by
  obtain ⟨a, b, rfl, hz, hc⟩ := h
  refine ⟨b, -a, by rw [transpose_vecMulVec, vecMulVec_neg], ?_, ?_⟩
  · simp [dotProduct_comm b, hz]
  · rwa [clen_neg, mul_comm]

lemma norm (h : Shear M) : ‖M‖ ≤ 1 := by
  obtain ⟨a, b, rfl, -, hc⟩ := h
  refine (norm_vecMulVec_le a b).trans ?_
  rw [← norm_clen, ← norm_clen b, ← norm_mul]
  exact (norm_mono (mul_nonneg (clen_nonneg _) (clen_nonneg _))
    (hc _ one_lt_two)).trans (norm_fixed_le _)

end Shear

/-- Flow of a linear shear (when `M² = 0`). -/
def slant (M : AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 := 1 + t • M

lemma slant_zero (M : AsymptoticMatrix3) : slant M 0 = 1 := by simp [slant]
lemma transpose_slant (M : AsymptoticMatrix3) (t) : (slant M t)ᵀ = slant Mᵀ t := by simp [slant]

namespace Shear
variable {M : AsymptoticMatrix3}

lemma slant_right (h : Shear M) (t) : M * slant M t = M := by
  rw [slant, mul_add, mul_one, mul_smul_comm, h.square, smul_zero, add_zero]

lemma slant_mul (h : Shear M) (t s) : slant M t * slant M s = slant M (t + s) := by
  change (1 + _) * slant M s = _
  rw [add_mul, one_mul, smul_mul_assoc, h.slant_right, slant, slant, add_comm t s,
    add_smul, add_assoc]

lemma slant_neg (h : Shear M) (t) : slant M t * slant M (-t) = 1 := by
  rw [h.slant_mul, add_neg_cancel, slant_zero]

lemma norm_slant (h : Shear M) (t) : ‖slant M t‖ ≤ max 1 ‖t‖ := by
  unfold slant
  trop [h.norm]

end Shear

end PressureFeedback.RankOneShear

end

end OAI.MathematicalPhysics.NavierStokes
