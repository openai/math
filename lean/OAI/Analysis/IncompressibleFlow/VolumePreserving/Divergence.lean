module

public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
public import OAI.Analysis.VectorCalculus.Adjugate

/-! # Incompressible motions have solenoidal velocity -/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace VolumePreserving.Motion

open scoped FastVector

@[simp] theorem coordDivergence_velocity (F : Motion)
    (t : ℝ) : coordDivergence (F.velocity t) = 0 := by
  funext y
  obtain ⟨x,rfl⟩ := (F.bijective t).2 y
  have h := hasDerivWithinAt_det_mul (s := Set.univ)
    (A := fun s => F.D s x) (F.hasDerivAt_D t x).hasDerivWithinAt
  simp only [det_D, mul_one, hasDerivWithinAt_univ] at h
  exact h.unique (hasDerivAt_const ..)

end VolumePreserving.Motion

end

end OAI.Analysis.IncompressibleFlow
