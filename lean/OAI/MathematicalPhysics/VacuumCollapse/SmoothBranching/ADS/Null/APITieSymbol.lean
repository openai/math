module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseFrequencies

/-!
# Ray current and response symbols

Data for implementing the change of variables at high-high sources
(ADS Xflat, Single-ray response, Quantization at the source).

Freeze the solder `e` and other coefficients at a source point with
spatial coordinate `q`. The exchange and high covectors are denoted
by `ξ` and `π` respectively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Action

class TieSym where
  /-- Ray current, as a covector on the connection input (no wall sign).
  Used on null tangents `n` with unit temporal component. -/
  jLow (e : Mat 4 4) (n : V 4) : Ix.a → ℂ
  /-- Regularized beat response at exchange covector `ξ`. Here `π`
  ranges in a neighborhood of the characteristic cone, and `a` is
  the aperture down to which caps are resolved. -/
  response (q : S3) (e : Mat 4 4) (a : ℝ) (ξ π : V 4) : Ix.State → ℂ
  /-- Quadratic density by polarization of the high states. -/
  rayGram (q : S3) (e : Mat 4 4) (π : V 4) : Matrix Ix.State Ix.State ℂ

export TieSym (jLow response rayGram)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
