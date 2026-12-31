module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieSource

/-!
# Spectral formulas for the one-ray estimates

A current at one point on the ray (apart from weights and sign),
and its combination with the correction via comparable-band
application of the Hessian. See ADS Xray "The one-ray and two-ray estimates".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro RM Action

/-- Broad band profile. -/
def ventProfile (l : ℝ) : ℝ :=
  bumpLow (l / 2 ^ 30) - bumpLow (l * 2 ^ 31)

/-- Enlarged spectral annulus with a broad plateau. -/
def vent [Period] (k : ℝ) : COp Ix.State Ix.State :=
  cutOp fun l _ => ventProfile (l / k)

variable [Period] [RawKit] [TieSym]

/-- Current expected from a ray density, at one point.
In bilinear pairing, this extracts the low connection at the point
and pairs against the variation of the root. -/
def rayCurrent (k : ℝ) (y : ESU) (e : Mat 4 4) (n : V 4) : StateField :=
  fun i => jLow e n ⬝ᵥ toFn (projectConn (cut k (cbar (unit i)))) y

/-- Combined source. Passed both the high covector `π` and the
corresponding ray tangent `n`. -/
def rayCombo (K : COp Ix.State Ix.State)
    (s : Tile) (k : ℝ) (y : ESU) (e : Mat 4 4) (π n : V 4) : StateField :=
  rayCurrent k y e n + vent k (K (rayTie s k e y π))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
