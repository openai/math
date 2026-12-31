module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.IdealAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManWeyl
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Build
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.NeckProof
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Shift

/-!
# Ideal ingress provider
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
public section
section
namespace Pulse.Old
open SmoothBranching

open SmoothBranching.ADS Old.Ideal

theorem idealProvider [Box.NewsAPI] [Static.API] [CurvatureAPI] [BianchiAPI]
    [SecondAPI] [Quiet.EdgeAPI] [AddressAPI]
    [NP.LegAPI] [Cartan.GeometryAPI] [Cartan.GaugeAPI] [SurfaceAPI] : IdealAPI where
  make {_ _ k j} h8 hk {row} hr := by
    let a : Canvas := ⟨k, h8, j, hk, row, hr.leg, hr.sample_match, _,
      Star.CoreClean.clean (hr.good hr.sample)⟩
    obtain ⟨r, hg, hd, ⟨n⟩⟩ := Neck.exists_neck hr.leg.seed
    refine ⟨r, hg, a.web.addr, WebAPI.sphere a.valid, fun R hR m hm => ?_⟩
    obtain ⟨c⟩ := Caravan.make (a := a) n hd hm ⟨R, hR⟩
    exact ⟨c.strand, c.ready⟩
  shift := Shift.shift

end Pulse.Old
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Old.idealProvider
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
