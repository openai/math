module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Paired laser: top-level interface

Both laser runs start from a rendering in pre-laser posture.
Forward we obtain a rendering in post-laser posture, with *full
stability*. In reverse, instead of full stability, we request the
spectral and illumination experiment of IV.Hd (see also IV.M).
We keep control of the calibrated marks throughout the experiment.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching Stabilization.Branching.Stab

open Stabilization.Branching.Cal

class FinaleAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] : Prop where
  forward {e : Env} (he : ∃ t, Rendered e false t) (hp : Fireproof e) (hf : e.n = 0) :
    ∃ s : Console e.θ, Fitted e true s ∧ Rendered e true s.toShow ∧ s.Stable
  reverse {e : Env} (he : ∃ t, Rendered e false t) (hp : Fireproof e) (hr : e.n ≠ 0) :
    ∃ (D : Pole.Dossier e.n) (d : EastDevice) (s : Pole.Mat e.n → Console e.θ),
      D.Valid e.θ ∧ D.Lit e.farm ∧
      ∀ x ∈ Pole.disk, Fitted e true (s x) ∧ (s x).site.shell = D.shell x ∧
        (s x).cmd.device = d ∧
        ∀ i ∈ d.keys, ContinuousWithinAt (fun y => (s y).cmd.knobs i) Pole.disk x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
