module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Time regularity

For chamber equations we use inputs right continuous in time. Solutions (between jumps)
are continuous with a right derivative (`HasDerivR`).
-/

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section
open Set

namespace RightDerivative

/-- Right continuous. -/
def ContinuousOnR {E : Type*} [TopologicalSpace E] (f : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ContinuousWithinAt f (I ∩ Ici t) t

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Continuous with prescribed right derivative (no derivative requirement
at right endpoint). -/
structure HasDerivR (f f' : ℝ → E) (I : Set ℝ) : Prop where
  cont : ContinuousOn f I
  deriv : ∀ t ∈ I, HasDerivWithinAt f (f' t) (I ∩ Ici t) t

/-- Continuous with prescribed right derivative at each point. -/
def HasDtR {X : Type*} (u g : ℝ → X → E) (I : Set ℝ) : Prop :=
  ∀ x, HasDerivR (fun t => u t x) (fun t => g t x) I

end RightDerivative

end

end OAI.Analysis.Calculus
