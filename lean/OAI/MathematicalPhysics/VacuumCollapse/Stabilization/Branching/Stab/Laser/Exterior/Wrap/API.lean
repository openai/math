module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap.Metadata
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Register
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Ray.World
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabPlayWedgeReference
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap

/-!
# Exterior outputs for the laser campaign

The persistent exterior metadata after aperture gluing; see
`SmoothBranching.Stab.Laser.Exterior.Wrap.Metadata`. See also
`SmoothBranching.Stab.Laser.Exterior.Wrap.Upper` for the upper-buffer certificate.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

class API [Requested] [Keys] [Album.Base] [Aperture.Data]
    [Port.Control.Base] [Ray.Layout] [Plan] [Mount] [Ray.Layout.Suit] [Data] : Prop where
  metadata {e} : Requested.valid e →
    Metadata e (board e) (Port.Control.Base.show0 e).ref (Ray.Layout.Suit.beam e).φ

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Wrap
