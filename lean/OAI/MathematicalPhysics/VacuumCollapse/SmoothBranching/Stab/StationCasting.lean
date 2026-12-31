module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStudio
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed

/-!
# Cast for genericity and for filming

Predicates of readiness and genericity used at the end of the ordinary
station construction and in calibration. Boot, feature selection, and
where these predicates are promised on the actual hardware.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

class Costumer where
  /-- Station ready for selecting hardware (post-laser). -/
  Primed : (e : Cal.Env) → Console e.θ → Prop
  /-- Desk for such a station. -/
  Staffed : (e : Cal.Env) → Desk e.θ → Prop

class Spotlight where
  /-- Genericity predicate. -/
  Featured : (e : Cal.Env) → Console e.θ → Prop

export Costumer (Primed Staffed)
export Spotlight (Featured)

open Ultra

class PrimedBoot [Cal.CoreSeed] [Costumer] : Prop where
  exists_primed : Ev (∃ s, Primed (Cal.CoreSeed.env.adapt Param.turf) s)

/-- Parameters and hardware to preserve when selecting for the spotlight. -/
structure Console.Preserves {θ : Turf} (t s : Console θ) : Prop where
  period : t.P = s.P
  rates : t.rates = s.rates
  scene : t.scene = s.scene
  east : t.east = s.east
  job : t.cmd.job = s.cmd.job
  presets : ∀ k ∈ s.cmd.job.presets, t.cmd.knobs k = s.cmd.knobs k

class SpotlightAPI [Costumer] [Spotlight] : Prop where
  select (e : Cal.Env) (s : Console e.θ) :
    Primed e s → ∃ t, Primed e t ∧ Featured e t ∧ t.Preserves s

class MasterCasting [Studio] [Cal.CoreSeed] [Costumer] [Spotlight] : Prop where
  staffed : Ev (Staffed (Cal.CoreSeed.env.adapt Param.turf) press.desk)
  featured : Ev (Featured (Cal.CoreSeed.env.adapt Param.turf) press.base)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
