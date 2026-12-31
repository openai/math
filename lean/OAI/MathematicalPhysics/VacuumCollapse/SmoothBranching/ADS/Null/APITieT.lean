module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Fiber

/-!
# The tie operator of the action

Interface: the quadratic correction of ADS Xflat.5 and its parameter-dependent inverse, on spectral arrays of
graph states. Extended complex bilinearly; on real fields the output is real.
The output's temporal frequency lies strictly below either input's. The
correction formula will involve only finitely many input and output bands,
so extends even to arrays not satisfying any growth condition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra RM Years

class Tie [Request] [Design] [Scene] where
  /-- The bilinear correction `T`. -/
  tie [UIdx] [Horizon] :
    CField Action.Ix.State →ₗ[ℂ] CField Action.Ix.State →ₗ[ℂ] CField Action.Ix.State
  /-- Transpose (for bilinear pairing), exchanging output and first input. -/
  coTie [UIdx] [Horizon] :
    CField Action.Ix.State →ₗ[ℂ] CField Action.Ix.State →ₗ[ℂ] CField Action.Ix.State
  /-- Inverse of `u ↦ u + tie u u`. -/
  untie [UIdx] [Horizon] : CField Action.Ix.State → CField Action.Ix.State

export Tie (tie coTie untie)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
