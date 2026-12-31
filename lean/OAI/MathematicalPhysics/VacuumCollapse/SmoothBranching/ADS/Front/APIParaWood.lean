module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaFlame

/-!
# The combined leading wave

Here we put the two parts of the leading wave together, and multiply
by the small factor. See ADS. This file fixes
terminology for density and dispersion of the result, as well as
a needed refinement of the medium-band path estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Ultra Action Years

namespace Lamp

variable [Request] [Design]

/-- Phase budget for the combined wave. -/
def load [Moment] : ℝ := N ^ (10 * Years.eta)

variable [Scene]

/-- The combined wave. -/
def glow [Lamp] [UIdx] (v : Veil) (φ : Bool → ℝ → SField WaveIx) : Wave :=
  m • (output true v (φ true) + output false v (φ false))

/-- Conditions on the fuel and phase. -/
def Blaze [Pace] [Span] [WGeo.Yard] [Press] [Cups]
    (v : Hy Veil) (φ : Hy (Bool → ℝ → SField WaveIx)) : Prop :=
  ∀ hot, Fire hot v (φ hot) load

end Lamp

variable [Request] [Design] [Scene] [Pace] [WGeo.Yard] [Press] [Cups]

/-- In the medium band the equation without the phase term works too. -/
class FlamePlusAPI [Lamp] [Kit] : Prop where
  base_drive [Span] {v : Hy Veil} {φ : Hy (ℝ → SField WaveIx)} {q : Hy ℝ}
    (h : Lamp.Fire false v φ q) :
    ∃ g : Hy Wave,
      Ev (Fits 1 g) ∧
      wnorm 1 g ≲[.subpow 0 m⁻¹] 1 ∧
      Lamp.SmallDual false (opPath (Lamp.output false v φ) - g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
