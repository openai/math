module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallDirectExperiment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tangent.Limits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# Success of regular tangent trials

ADj. Finite tests before the diagonal over seeds and test windows.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open ADS.Tangent Ultra ScaleClock SweepTime

class RegularTrial [Request] [ScaleClock] [SweepTime] : Prop where
  meets : ∀ E ∈ Eligible, ∀ ts : List E.Test,
    Ev (Shared R O Request.k (fun X o => E.Hit R O X o Request.k ts))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
