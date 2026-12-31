module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Data
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill.Hearth
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Aperture.Aperture
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabLaserPlan
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill

/-!
# Fill, exit interface

The first laser extension and its mild auxiliary model, at the
chosen campaign data. See Hn2; see `Fill.Data` and `Fill.Hearth`
for more on the input and output data.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Filter Set SmoothBranching.Ultra Port.Control
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

open Port.Control.Base (show0)

/-- We also record the low order estimates (from the column
preparation in this step) for later continuations. -/
structure Tone {θ : Turf} (τ : Take θ) (b : Hy (Band θ)) : Prop where
  field : b.u ≲g[Ground.Iso (θ.S/4) univ] 1
  eqn : Ev (EqOn (τ.dF b.u).uncurry 0 (sp ⁻¹' Ha.ki))

/-- The filled wedge and auxiliary model. -/
class API [Requested] [Keys] [Album.Base] [Base] [Plan] [Aperture.Data]
    [Cusp.Engine] [Rim] [Data] [Aux] : Prop where
  grown {e} : Requested.valid e →
    Grown (show0 e).toTake (show0 e).ref (Plan.mold e) (rim e)
      (Aperture.view e) (Aperture.band e) (arc e)
  warm {e} : Requested.valid e → ∀ p : Hy (Cue e), Ev (‖p‖ < 6) →
    Hearth e.θ (show0 e).P (show0 e).toTake.γ
      ((show0 e).scene.lc ((arc e).fn p).u).uncurry
      ((rim e).cap (-1)) ((rim e).D (Aperture.view e p) (-1) 0) (hearth e p)
  beam {e} : Requested.valid e → ∀ p : Hy (Cue e), ‖p‖ ≲ 1 →
    Tone (show0 e).toTake (Album.Base.beam e p).band
  echo {e} : Requested.valid e → ∀ z : Hy ℂ, Ev (‖z‖ = 1) →
    ∀ (i : OKey e) (w : Hy ℂ), ‖w‖ ≲ 1 →
      Tone (show0 e).toTake (Album.Base.echo e z i w).band

export API (grown warm)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Fill
