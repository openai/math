module

public import OAI.Analysis.VectorCalculus.ScopedInstances

/-!
# Composition and spatial differentiation of time-dependent fields

For fields on ℝ³, `atPositions` composes in the spatial variable, `dx`
takes its derivative, and `applyTo` applies a time-dependent linear map
at each point.
-/

open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open scoped FastNormed FastVector

namespace OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FieldOps

@[expose] public noncomputable section

/-- Time-dependent field. -/
abbrev Film (E) := ℝ → R3 → E

variable {E : Type*}

/-- Spatial composition. -/
def atPositions (f : Film E) (X : Film R3) : Film E := fun t => f t ∘ X t

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Spatial derivative. -/
def dx (u : ℝ → R3 → E) := fun t => fderiv ℝ (u t)

/-- Apply operators pointwise. -/
def applyTo (g : Film (R3 →L[ℝ] E)) (z : Film R3) : Film E := fun t x => g t x (z t x)

end

end OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.FieldOps
