module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AttachReady
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.ESeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSurface
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteWorld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteBridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreAnchored

/-!
# Preparation for attachment: calibration match

This verifies for the working site that the setup for attachment
(in particular rank and access) is obtained with the same tangent
geometry as used for chamber merger.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AttachLog

set_option autoImplicit false

public section

open Ultra Merger Stab

theorem ready [Target] [Fork] [Device] [Program] [Bench] [Scope] [Venue]
    [SiteCore] [SiteData] [SiteBridge] [HeaderWorld] [AccessAPI]
    [Stock] [Channel] [CPU.Annual] [CoreSeed] [ELog] [AttachLog]
    [CoreSeedOK] [CoreAnchored] [ESeal] [SurfaceChannel] [AttachOrigin] :
    AttachReady := by
  constructor
  filter_upwards [AttachOrigin.ev, SurfaceChannel.later, CoreSeed.adapt_turf, ESeal.ev,
    CoreSeedOK.crease, CoreSeedOK.turf, CoreAnchored.anchored,
    (Std.const (100 * Target.r + 1000000)).lt_giant (by decide : 0 < 10)]
    with i origin hsite hadapt stamp crease turf anchor large
  rw [origin]
  change labEnv = _ at hadapt
  rw [hadapt] at hsite
  have head := hsite.good.header
  have heart := hsite.good.heart
  have hz := head.farm.proper
  have stage := heart.dwells.stage
  have pinned := @Stamp.pinned ELog.base ELog.issue ELog.gauge ELog.core ELog.pin _ _ _ _ _ _ _ stamp
  have ripe := (heart.ranked pinned).continuous_line hz stage (by simpa [Farm.j] using head.isCd)
  refine ⟨crease, @Attach.SetupOK.mk _ (_) hz ?_ stage (heart.access.pins pinned)
    ripe anchor head.release head.wards, ?_⟩
  · change _ ≤ CoreSeed.env.θ.W
    rw [turf]
    exact large.le
  · let := ELog.base
    let := ELog.issue
    let := ELog.gauge
    let := ELog.core
    let := ELog.pin
    obtain ⟨ep, raw, ext, sr, se⟩ := stamp.pin
    refine @Attach.Placement.mk (_) _ _ stamp.base ?_ ?_ stamp.small ⟨ep, ext, se⟩
    · intro b t x hx
      rw [stamp.graph (crease.symm.trans b)]
      exact Geometry.Sheet.ext_radius hx
    · intro e he
      rw [raw.uniq e he.toTrapped]
      exact sr

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.AttachLog.ready

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.AttachLog
