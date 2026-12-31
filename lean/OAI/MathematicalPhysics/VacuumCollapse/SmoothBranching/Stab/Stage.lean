module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Show

/-!
# Stage

Two variants of the calibrated-station invariant used from rendering
through genericity and firmware bootstrap (Xm, Xo). The laser flag
indicates whether we have passed to the post-laser posture and cap
requirement (cf. `Cal.SiteGood`); it does not by itself encode stability
of the played monodromy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

class Stage where
  /-- Exact undetuned station with calibrated site and play rank. -/
  Bare (env : Cal.Env) (laser : Bool) (s : Show env.θ) : Prop
  /-- Like `Bare`, with built tape. -/
  Rendered (env : Cal.Env) (laser : Bool) (s : Show env.θ) : Prop

export Stage (Bare Rendered)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
