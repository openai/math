module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed.APIChamber

/-!
# Chamber properties of the background for capping

Through polynomial radii in core units the arena exterior for capping
is unchanged from the input portrait. In particular this allows
transferring the chamber conditions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

@[expose] public section

open Ultra Filter
open scoped Topology

variable [Request] [Design] [Scene]

class ArenaPortraitAPI [Portraits] [Arenas] : Prop where
  delta : Arenas.δ = Portraits.δ
  rho : Arenas.ρ = Portraits.ρ
  core {p : Hy (V 4)} : rad (sp p) ≲[Launch.bh] 1 →
    Ev (arena.corePhy .cap =ᶠ[𝓝 p] corePhysical portrait.g)
  near : Ev (∀ p : V 4, rad (sp p) ≤ 10 →
    arena.corePhy .cap =ᶠ[𝓝 p] corePhysical portrait.g)

class PortraitChamberAPI [Portraits] : Prop where
  ready : Seed.Chamber.Ready Portraits.δ Portraits.ρ (corePhysical portrait.g)

class ArenaChamberAPI [Arenas] : Prop where
  ready : Seed.Chamber.Ready Arenas.δ Arenas.ρ (arena.corePhy .cap)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
