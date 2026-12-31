module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Encore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra

/-!
# Solo glider duties

For the `Unary` score we deliver among other things the basic shift
law. This will help also when checking paired azimuthal repetitions.
We also need agreement for a lighter cut in `Era`. See
`Glide.Cellar` for the deeper replay and recrop principles.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

/-- First stage plus the specific shift law. -/
class ReelEnd : Prop where
  score [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.fly.Score
  spin [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.role = .fly → ∀ v w t z, a.Spin v w t z (offset t z)

/-- Agreement through the later radial strips. -/
class Recut : Prop where
  survey [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.role = .fly → a.crop = .full → ∀ v, a.Surveyed v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
