module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Fill.Helmet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserPlan
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Aperture.Aperture

/-!
# Upper compatibility of the aperture laser
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Wrap

set_option autoImplicit false

@[expose] public section

class Upper [Requested] [Keys] [Album.Base] [Aperture.Data] [Port.Control.Base] [Plan] :
    Prop where
  helmet {e} : Requested.valid e →
    Fill.Helmet (Port.Control.Base.show0 e).ref (Plan.mold e)
      ((Aperture.band e).map (Fill.flatten.comp Band.u))
      ((Aperture.band e).map (Fill.flatten.comp Band.source))
      ((Album.guide e).map (Fill.flatten.comp (Band.u.comp Album.band)))
      (Aperture.view e) 6 (e.θ.S + 10500 * e.θ.B)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Exterior.Wrap
