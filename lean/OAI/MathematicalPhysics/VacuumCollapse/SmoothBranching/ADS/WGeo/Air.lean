module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIOpticDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WaveBud

/-!
# Optical potential in the primary chart

Reflecting proof; definitions for the compensated problem of ADS §H.
We probe on the radial sphere at center time 0; this gives the decision
map for radial delay. The scalar and common-field corrections are as
for the model gradient `Bud.G`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Pack Wave

variable [Request] [Design] [Block] [Loom]

/-- Flat (self) contribution. Each nonzero Fourier coefficient
contributes. We do not have satellites here. -/
def air (X : Sheaf) (n : KS2) : K :=
  ∫ᶻ w, (afOpt 0 (X w) (X w) ((2 : K) • momUnit n, 0)).re ∂gridZ

/-- Model delay including compensations. -/
def miss [Through] (b : Bud) : KS2 → K :=
  air b.X + b.pot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
