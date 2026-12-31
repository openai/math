module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Report
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Deform
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

/-!
# Probe realization with replicas

Hj3.3. At a rendered pre-laser station the number of replicas needed is
bounded, independently of the poses and polarizations. Given poses with
pairing/private geometry, we obtain regular windows; for each requested
narrowing, there is a two-parameter test by actual station samples, with the
wave estimates at a winning replica.

`hy` data use a single large frequency and tiny cube step.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Generic
open Branching.Stab SmoothBranching.Stab Branching.Stab.Port SmoothBranching.Stab.Port SmoothBranching.Ultra Cal

class ProbeAPI [Tracks] [Stage] : Prop where
  reports {e : Cal.Env} {s : Show e.θ} :
    Rendered e false s → ∃ n, ∀ v : Stack n, v.Valid e.farm (Cal.cap false) s.site.shell →
      ∃ w, v.Ready s.site.shell w ∧ ∀ ε : ℝ, 0 < ε →
        ∃ (σ : Hy (Grid (Show e.θ))) (i : Fin n),
          Deform e s σ ∧ v.Report s.site.shell w ε (siteGrid σ) i

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
