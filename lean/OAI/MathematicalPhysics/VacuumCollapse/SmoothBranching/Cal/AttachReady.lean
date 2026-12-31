module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Setup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.RollFuel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalELog
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.CoreSeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue

/-!
# Preparation for attachment

Taking the working station itself as the station which we will attach
to quiet ends. The preparation has two parts:

* access and anchor at the same tangent station, with the same
  normalized fields as for `ELog`;
* ability to splice out from that station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra

class AttachLog where
  setup : Hy Attach.Setup

class AttachReady [Target] [Fork] [ELog] [AttachLog] : Prop where
  ev : Ev (fun [UIdx] =>
    (@Attach.Setup.z AttachLog.setup).crease = Fork.crease ∧
    @Attach.SetupOK _ AttachLog.setup ∧
    @Attach.Placement AttachLog.setup ELog.base ELog.core)

class RollOK [ELog] [AttachLog] : Prop where
  ev : Ev (fun [UIdx] => @Attach.RollSupport AttachLog.setup ELog.core)

open Stab

/-- Origin used to obtain both parts. -/
class AttachOrigin [CoreSeed] [Program] [Bench] [Venue] [Stock] [AttachLog] : Prop where
  ev : Ev (fun [UIdx] =>
    AttachLog.setup =
      ⟨CoreSeed.env.zone,
        (Venue.site working).shell.p,
        (Venue.site working).shell.g,
        CoreSeed.env.farm.anchor⟩)

namespace AttachLog

variable [CoreSeed] [Program] [Bench] [Venue] [Stock]

@[instance_reducible] def record : AttachLog where
  setup :=
    ⟨CoreSeed.env.zone,
      (Venue.site working).shell.p,
      (Venue.site working).shell.g,
      CoreSeed.env.farm.anchor⟩

theorem origin : @AttachOrigin _ _ _ _ _ record :=
  @AttachOrigin.mk _ _ _ _ _ record (.of_forall rfl)
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.Cal.AttachLog.record SmoothBranching.Cal.AttachLog.origin

end AttachLog

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
