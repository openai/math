module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteData
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Fork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Environment of the calibration

`CoreSeed` names the site environment selected in calibration, including
the circuit plan. This is fixed early; later choices (including the
representative station and factory) will be made above it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra

class CoreSeed where
  env : Hy Env

class CoreSeedOK [CoreSeed] [Fork] : Prop where
  std : Std Param.YY CoreSeed.env
  turf : Ev (CoreSeed.env.θ = Param.turf)
  crease : Ev (CoreSeed.env.crease = Fork.crease)

class CorePinned [CoreSeed] : Prop where
  ev : Ev (CoreSeed.env.pinned = true)

/-- Force the turf to match, for use with dependent data. -/
def Env.adapt (env : Env) (θ : Turf) : Env :=
  { env with farm.zone.θ := θ }

@[simp] theorem Env.adapt_same (env : Env) : env.adapt env.θ = env :=
  rfl

theorem CoreSeed.adapt_turf [CoreSeed] [Fork] [CoreSeedOK] :
    Ev (env.adapt Param.turf = env) := by
  filter_upwards [CoreSeedOK.turf] with i hi
  rw [← hi, Env.adapt_same]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
