module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrozenBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Frozen

open Analysis.AsymptoticField Packet ElasticDrive
open scoped FastCol FastPack

variable [Scale]

/-- Error in pressure units through degree two. -/
abbrev err : ℝ := ‖A‖ * Real.exp (-0.286)

/-- Approximation on the full core solver domain. -/
class Match [Data] [Vacuum] [Elastic] [DirectMap] : Prop where
  approx {μ w} {s : State} (hs : s.Core μ w) :
    WOver (s.psi - (disp s.Pk + K • kp s.gr + quad s.Pk (kp s.gr)))
      tWeight Set.univ (.const err)

/-- Besides the pressure mismatch we also read off the angular momentum
to quadratic accuracy through the interaction core. This is an input
to computing spin harmonics (Paper II A9.5). Here it suffices to give
the comparison for the unmasked narrow solver (still allowing feeds).
-/
class Twist [Data] [Elastic] [DirectMap] [ElasticDrive.Base]
    [Vacuum] [GratingSpectrum] [Ride.Solver] :
    Prop where
  approx {s : State} (hs : s.Core false .narrow) :
    WOver (kp (s.spin .spin - torque s.Pk)) tWeight
      {x | ‖Frame.z x‖ ≤ Real.exp Ex.b ∧ ‖x.2 - 1‖ ≤ ‖D‖ ^ 2 / ‖K‖}
      (.const err)

end HarmonicTransfer.Frozen

end

end OAI.MathematicalPhysics.NavierStokes
