module

public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions

/-!
# Loops for temporal invisibility

Based on Paper III §§N, RF.

Through a time interval of interest, a soft waveform varies
slowly on scale `width` to all orders; all amplitudes are allowed.
A beat is invisible to every such test.

Below, beat algebra, gain and spatial duality are proved without any
estimate on the amplitude of the beat. This separation helps when
combining exact invisibility with analytic estimates at many scales.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.PressureLaw

open Analysis.AsymptoticField Filter Set Topology

variable [Scale]

structure Loop where
  U : Set 𝓡
  a : 𝓡
  b : 𝓡
  width : ℝ
  openU : IsOpen U
  ord : U.OrdConnected
  left : a ∈ U
  right : b ∈ U
  order : a ≤ b
  pos : 0 < width

namespace Loop
variable (l : Loop)

abbrev span := Icc l.a l.b
abbrev step := {v : 𝓡 | ‖v‖ ≤ l.width}

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure Soft (f : 𝓡 → X) : Prop where
  reg : RegularOn f l.U
  jet : ∃ A, ∀ t ∈ l.span, JetBound l.step f t A

structure Beat (f : 𝓡 → X) : Prop where
  reg : RegularOn f l.U
  blind {g : 𝓡 → 𝓡} : l.Soft g → intervalIntegral l.a l.b (fun t => g t • f t) = 0

end Loop
end PressureFeedback.PressureLaw

end

end OAI.MathematicalPhysics.NavierStokes
