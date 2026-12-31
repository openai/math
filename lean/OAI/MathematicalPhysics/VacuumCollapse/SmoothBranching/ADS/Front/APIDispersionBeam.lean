module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIParaWood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APICrossing

/-!
# Dispersion for the combined wave

Interface between the leading-wave construction and the null estimates.
We shall supply packet dispersion (as tested against short crossings) on
each relevant local scale. Compare ADS Xflat.

The conclusion asks for gains in path norm, not just energy; and also
a stronger path regularity, modulo an error.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Ultra Years

class DispersalAPI [Request] [Design] [Scene] [Pace] [WGeo.Yard] [Press] [Cups]
    [Lamp] [RakeData] : Prop where
  disperse [Span] {v : Hy Veil} {φ : Hy (Bool → ℝ → SField WaveIx)}
    (h : Lamp.Blaze v φ) (i : HPane) (c : Hy ℝ) (hc : c * m ≲[faint] N ^ (10^6 * Years.eta)) :
    Null.Dispersed i (c • Wide i (Lamp.glow v φ))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front
