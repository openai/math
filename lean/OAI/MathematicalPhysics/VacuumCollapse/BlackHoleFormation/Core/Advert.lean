module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.AnchorProof
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Calibration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter.Facet.StationSource
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Emitter tests at the anchor
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
public section
section
open SmoothBranching
open scoped SmoothBranching.Ultra.UPar

open SmoothBranching.Ultra SmoothBranching.Cal SmoothBranching.Stab SmoothBranching.Geometry SmoothBranching.Emitter SmoothBranching.Emitter.Facet SmoothBranching.Slope

class Advert [Anchor] : Prop where
  ev : Ev (fun [_] => @Emit.Setup Anchor.base)

attribute [local instance] anchor

theorem advert [Target] [SiteCore] [SiteData] [Stab.Bench] [Scope] [Venue]
    [Stock] [Program] [CoreSeed] [Snapshot] [BootPlan] [BootPlanOK] [CorePlan]
    [HeaderFace] [SiteAssets] [HeaderWorld] [Frame.ReadingAPI]
    [Hb.SeamAPI] [Hb.EndAPI] [Sheet.RayAPI] [Sheet.LabelAPI] [Sheet.QuotientAPI]
    [Bichar.Concord] [Slope.API] [ContactAPI] [Emit.CalibrationAPI] :
    Advert where
  ev := by
    filter_upwards [Snapshot.fix, BootPlanOK.good, CorePlan.plan,
      show Ev (3 ≤ Param.Λ) by upar] with _ hf hd he h
    rw [← he] at hd
    have hs : (300 : ℝ) ≤ labEnv.θ.S := by
      have := hf.cdI
      unfold Merger.reserve at this
      exact_mod_cast show 300 ≤ labEnv.θ.S by omega
    obtain ⟨_, hp⟩ := Shore.porch hf.good ⟨hs, Param.Λ, h, hd⟩
    let := Anchor.base
    exact Emit.CalibrationAPI.setup hp

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.Core.advert

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
