module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayerExponents
public import OAI.Analysis.AsymptoticField.Vector
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity
public import OAI.Analysis.AsymptoticField.UltrametricContinuousFunctions

/-!
Commands to adjust guide heights (A5.9). One normalized radial function for
each tier and each of the two planes. The number of tiers is standard finite.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip

open Analysis.AsymptoticField
open scoped BoundedContinuousFunction

abbrev Tier := Fin numTiers

variable [Scale] [Params]

/-- Current rate when entering tier i; also used after last tier. -/
def freq (i : ℕ) :=
  Real.exp (Ex.trim / 10000 ^ (numTiers + 2 - i))

/-- A height function for each guide plane, in normalized horizontal coordinates. -/
abbrev Height := Bool → AsymptoticVector2 → 𝓡

def Radial (f : AsymptoticVector2 → 𝓡) : Prop :=
  ∀ x y : AsymptoticVector2, x ⬝ᵥ x = y ⬝ᵥ y → f x = f y

/-- Admissible trim-command function on one plane at rate R. No support. -/
structure Actuator (R : ℝ) (f : AsymptoticVector2 → 𝓡) : Prop where
  reg : Regular f
  radial : Radial f
  jet : ∀ x, JetBound {v | ‖v‖ ≤ R⁻¹} f x 1

abbrev Ctrl := Tier → Bool → AsymptoticVector2 →ᵇ 𝓡

def Ctrl.Good (c : Ctrl) : Prop :=
  ∀ (i : Tier) b, Actuator (freq i) (c i b)

class CtrlAPI : Prop where
  box : ∀ [Scale] [Params], IsBox {c : Ctrl | c.Good}

end HarmonicTransfer.Tip

end

end OAI.MathematicalPhysics.NavierStokes
