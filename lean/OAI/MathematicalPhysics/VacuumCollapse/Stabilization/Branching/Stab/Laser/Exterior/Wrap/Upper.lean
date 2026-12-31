module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

/-!
# Upper compatibility of the aperture laser
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

noncomputable section

section

variable [Keys] [Album.Base] [Port.Control.Base] [Ray.Layout] [Plan] [Mount]
variable (e : Cal.Env)

structure Window (δ : ℝ) : Prop where
  pos : 0 < δ
  sees (z : V 3) (hz : ‖z‖ < δ) :
    z ∈ (board e).M.box (board e).tag ∧ (board e).S.bot < z 0 ∧
    (board e).S.ρ z < (board e).S.R ∧ ‖z‖ ≤ (board e).M.rad

/-- The width is fixed from initial geometry, before choosing
passive durations whose choice can depend on this very width. -/
def windowWidth : ℝ :=
  Classical.epsilon (Window e)

end

class Upper [Requested] [Keys] [Album.Base] [Aperture.Data] [Port.Control.Base] [Plan]
    [Ray.Layout] [Mount] : Prop where
  helmet {e} : Requested.valid e →
    ∃ d, Fill.Helmet.Fit (Port.Control.Base.show0 e).ref (Plan.mold e)
      ((Aperture.band e).map (Fill.flatten.comp Band.u))
      ((Aperture.band e).map (Fill.flatten.comp Band.source))
      ((Album.guide e).map (Fill.flatten.comp (Band.u.comp Album.band)))
      (Aperture.view e) (e.θ.S + 10500 * e.θ.B) d 6 ∧ d.δ = windowWidth e

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
