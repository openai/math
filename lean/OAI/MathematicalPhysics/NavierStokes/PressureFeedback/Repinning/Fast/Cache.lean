module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger

/-! # Optional specialization cache for the station spaces
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol

variable [Scale] [p : Params]

namespace Fast

variable {d : ℕ}

fast_space 𝓡 (Col (VJet d))

fast_instances (𝓡 → Col (VJet d)) [Zero, Add, Sub, Neg, AddCommGroup,
  AddCommMonoid, SMul 𝓡, Module 𝓡, TopologicalSpace]

fast_instances TwoRegionControl.Wind [Zero, Add, Sub, Neg, AddCommGroup,
  AddCommMonoid, SMul 𝓡, Module 𝓡, TopologicalSpace]

fast_instances Clip [Zero, Add, Sub, Neg, AddCommGroup,
  AddCommMonoid, SMul 𝓡, Module 𝓡, TopologicalSpace]

local notation "wire" => 𝓡 → Col (VJet d)

fast_instances (wire × wire × Clip) [Zero, Add, Sub, Neg, AddCommGroup,
  AddCommMonoid, SMul 𝓡, Module 𝓡, TopologicalSpace]

fast_instances (wire × wire × wire × Clip) [Zero, Add, Sub, Neg, AddCommGroup,
  AddCommMonoid, SMul 𝓡, Module 𝓡, TopologicalSpace]

end Fast
end PressureFeedback.Repinning

end

end OAI.MathematicalPhysics.NavierStokes
