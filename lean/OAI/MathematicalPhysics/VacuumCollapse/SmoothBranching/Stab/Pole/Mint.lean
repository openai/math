module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Iris.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Take.IVPoleKite
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Minting the passive correction

For the packet experiment in Hm5, Hp1. We must pay for the difference
between actual and macroscopic packets. Even at the target pole, by
solving modulo actuator columns; the correction costs infinitesimal
in actuators. For the all-orders field difference, use the laser
response one more time; for the final finite-regularity small error
we can use a rough solve.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab Stabilization.Branching.Stab.Pole

open Ultra SmoothBranching.EAlg Stabilization.Branching.EAlg Pigment Iris
open SmoothBranching.Stab.Laser Stabilization.Branching.Stab.Laser SmoothBranching.Stab.Laser.Ray Stabilization.Branching.Stab.Laser.Ray SmoothBranching.Stab.Port.Control Stabilization.Branching.Stab.Port.Control
open scoped FastInstances Weyl.Fast Cx

variable [Keys] [Base] [Album.Base] [Plan] [Fill.Rim] [Layout]
    [Tracks] [Lamp] [FixM] [Requested]

class MintAPI : Prop where
  mint {e : Cal.Env} (he : Requested.valid e)
      {p : Hy (Cue e)} (hp : Ev (‖p‖ < 4.5))
      {z : Hy ℂ} (hz : Ev ((Base.show0 e).Pinning (Album.Base.R e) p.1 z true))
      {δ : Hy ℝ} (small : δ ≺[pulse.sub] 1) (lower : Ev (pulse.a ≤ δ))
      {w : Fin e.n × Fin e.n} {T : ℝ} (dur : T = Layout.duration e (.win w))
      {F : Tri.Triple (Ground (Ten ℝ))} (gift : Gift e δ w T F) :
    ∃ (s : Hy (Cx (Song e.θ))) (c : Hy (Cx (V e.n))), ‖c‖ ≺ 1 ∧
      Ev ((FixM.now e p).Kite z
        (Probe.prompt (Base.show0 e).P T (F .hi) z -
          Probe.prompt (Base.show0 e).P T (F .lo) z +
          (Lamp.source e).send (Base.show0 e).P z c) s)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pole
