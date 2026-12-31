module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationCasting
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Keyed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteAssets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gear.Baffle

/-!
# Dressing for calibration

After stabilization choose a station for calibration. It still
has the post-laser properties, and has a gallery of beams as needed
in genericity.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

open Cal

class Primer [Tracks] [Stage] [Costumer] : Prop where
  prime {e : Env} {s} : Rendered e true s → s.Stable → ∃ t, Primed e t

class PrimedAPI [Tracks] [Stage] [Costumer] : Prop where
  rendered {e : Env} {s} : Primed e s → Rendered e true s.toShow
  keyed {e : Env} {s} : Primed e s → Keyed e s.site s.cmd
  stable {e : Env} {s} : Primed e s → s.Stable
  grand {e : Env} {s} : Primed e s → ∃ G, Grand e true s.site G
  baffled {e : Env} {s} : Primed e s → s.cmd.rack.Baffled e.θ s.P s.I s.damp
  shrouded {e : Env} {s} : Primed e s → s.cmd.rack.Shrouded s.P s.damp

/-- Implementation-friendly accessories. -/
class Accessories [Costumer] [Hb.Skill] : Prop where
  ready {e : Env} {s} : Primed e s → s.cmd.kit.Ready s.cmd.job
  dir {e : Env} {s} : Primed e s → ∀ i, ∃ q : ℚ, s.cmd.device.dir i = q
  simple {e : Env} {s} : Primed e s → s.damp.Simple s.P

namespace Costumer.Primed
export PrimedAPI (rendered keyed stable grand baffled shrouded)
export Accessories (ready dir simple)
end Costumer.Primed

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
