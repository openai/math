module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Sense.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamModeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf

/-!
# Sensor bank detection at the generic station (Cf)
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Code Weyl Generic.Sense

def Console.Detects [Tracks] {θ : Turf} (s : Console θ) : Prop :=
  ∀ (L : Finset Link) (d : ℕ),
    (∀ e ∈ L, e ∈ s.cmd.job.c.links) → 1000 * d < θ.B → 4 * (Mono.box d).card < L.card →
    Senses s.site.i s.mode (fun m => m.gain s.rates.weight ≤ θ.α ^ 9) d (fun e : L =>
      sensor (s.cmd.kit.sample s.cmd.job s.site.i s.cmd.knobs 0) s.cmd.job.d e)

class Sensory [Tracks] [Bench] [Scope] [Venue] [Display] [Stock] : Prop where
  detects : Ev (view generic Param.turf).Detects

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
