module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Emit.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldSignalFinal

/-!
# Short stride after calibration

Use the through-chamber communication tests installed at the station,
available also without a station tangency. Choose one short common stride
also sufficient for the emitter tests. The coded law can use longer strides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut

set_option autoImplicit false

section
open SmoothBranching

open Filter SmoothBranching.World SmoothBranching.World.Signal Core

public theorem stationBus [FlashAPI]
    [Target] [Attach.Setup] [Attach.SetupBasic]
    [BaseStation] [ECore] [Attach.PlacementBasic] : Bus := by
  rw [Attach.PlacementBasic.station]
  have h := Attach.SetupBasic.floor
  exact station_bus _ h.base h.cd₂ Attach.SetupBasic.release h.flash

public theorem chooseStride [BaseStation] [BaseOK] [Bus] [Emit.Setup] {P : Prop}
    (k : ∀ [Stride] [BusStride] [Emit.Stage], P) : P := by
  obtain ⟨n, hn, bus, emit⟩ :=
    ((eventually_gt_atTop 0).and (Bus.stride.and Emit.Setup.stride)).exists
  let : Stride := ⟨n, hn⟩
  exact @k _ (bus rfl) (emit rfl)

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Core] attribute [instance] BlackHoleFormation.CoreOut.stationBus

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.CoreOut
