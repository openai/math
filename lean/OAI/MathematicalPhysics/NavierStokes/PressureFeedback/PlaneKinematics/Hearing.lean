module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PlaneKinematics.Basic
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Response of a shear device to pre-device histories

This is the local version (one fixed device) of the reader
conditions used for synthesis (III §RL). Compare the `KernelSynthesis.Oracle` type: the
`Shape` history is the result of some preparation; the hearing
measures a tangent history there. The nominal histories will stay
inside a small tube, whereas tangent histories needn't be small.

This tiny common interface separates the local response algebra
(`PressureFeedback.ShearTransfer`) from the rest of the construction.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PlaneKinematics
open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Accepts shape history and tangent history; returns a scalar. -/
abbrev Hearing := (𝓡 → Shape) → (𝓡 → Shape) → 𝓡

namespace Hearing

abbrev panel := Icc (-1 : 𝓡) 1

/-- Admissible *nominal* history near a reference. -/
structure Near (I : Set 𝓡) (ref : 𝓡 → Shape) (ε : ℝ) (g : 𝓡 → Shape) : Prop where
  ni : NearlyInternalOn g I
  close : ∀ t ∈ I, ‖g t - ref t‖ ≤ ε

/-- Analytic family (jointly NI also through the boundary panel). -/
structure Plot (I : Set 𝓡) (g : 𝓡 → 𝓡 → Shape) : Prop where
  ni : NearlyInternalOn (Function.uncurry g) (panel ×ˢ I)
  disc : ∀ t ∈ I, Disc fun z => g z t

/-- Analytic on the tube; linear in tangents at the reference. -/
structure OK (I : Set 𝓡) (ref : 𝓡 → Shape) (ε : ℝ) (l : Hearing) : Prop where
  ni : ∀ {A : Type} {A₀ : ℕ → Type} [Model A A₀]
    {S : Set A} {g v : A → 𝓡 → Shape},
    NearlyInternalOn (Function.uncurry g) (S ×ˢ I) → (∀ z ∈ S, Near I ref ε (g z)) →
    NearlyInternalOn (Function.uncurry v) (S ×ˢ I) →
    NearlyInternalOn (fun z => l (g z) (v z)) S
  congr : ∀ {g v g' v'}, Near I ref ε g →
    EqOn g g' I → EqOn v v' I →
    l g v = l g' v'
  plot : ∀ {g v}, Plot I g → (∀ z ∈ panel, Near I ref ε (g z)) → Plot I v →
    Disc fun z => l (g z) (v z)
  linear : ∀ {v w}, NearlyInternalOn v I → NearlyInternalOn w I → ∀ a : 𝓡,
    l ref (a • v + w) = a * l ref v + l ref w

end Hearing
end PressureFeedback.PlaneKinematics

end

end OAI.MathematicalPhysics.NavierStokes
