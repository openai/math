module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib

/-!
# Writing placements

Annulus and placement choices for actual schedules, with guarantees
available for proving environment tests.

Recall `ann0` can be used at startup; in particular for main it is
exactly the data used before the schedule, in the early planning. The
`ann` to be used throughout has its actual depth origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Writer

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stage Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop]
  [Fleet] [Cap]

/-- Choice at a lane. -/
structure Given (l : Lane) (g : Hy MetricR)
    (r : Hy (Ann ℝ)) (z : Hy (ℤ → Spot ℝ)) : Prop where
  metric [UIdx] : r.gCart = g
  echo : Echoed (.base l) (Ann.shadow r) r (annWidth l)
  related : Related l (Ann.shadow r) (Spot.shadow (z 0))
  placed : (Spot.shadow (z 0)).Placed (Ann.shadow r) firstMenu (firstF l)
  link : (Spot.shadow (z 0)).Link (z 0)

section
variable [FinalMain] [Early]

class Main [Play] where
  ann : Hy (Ann ℝ)
  spot : Hy (ℤ → Spot ℝ)
  good : Given .main FinalMain.metric ann spot
  raw [UIdx] : (ann : Ann ℝ) = { Early.ann with pdag := ann.pdag }
  anticipated : Ann.shadow ann = Early.annK
  placement (i : ℤ) (h : 0 ≤ i) : Ev ((spot i : Spot ℝ) = Early.spot i)

variable [Play] [Main]

def Main.ann0 : Hy (Ann ℝ) := Early.ann

stage_main 2960000 Main.ann
stage_main 2960001 Main.ann0
stage_main 2960002 Main.spot

section
variable [MainEnv]
theorem main_ann [Main.ann.Packed] [UIdx] : MainEnv.env.ann = Main.ann :=
  Bus.get_eq Main.ann.Packed.eqn
omit [Ridge] [Loop] [Fleet] [Cap] [FinalMain] [Main] in
theorem main_ann0 [Main.ann0.Packed] [UIdx] : MainEnv.env.ann0 = Early.ann :=
  Bus.get_eq Main.ann0.Packed.eqn
theorem main_spot [Main.spot.Packed] [UIdx] : MainEnv.env.spot = Main.spot :=
  Bus.get_eq Main.spot.Packed.eqn
end
end

section
variable [FinalDisk]

class Disk [Play] where
  ann : DiskID → Hy (Ann ℝ)
  spot : DiskID → Hy (ℤ → Spot ℝ)
  good (i) : Given (.disk i) (FinalDisk.metric i) (ann i) (spot i)

variable [Play] [Disk]

def Disk.ann0 (i : DiskID) : Hy (Ann ℝ) := Disk.ann i

stage_disk 2960000 Disk.ann
stage_disk 2960001 Disk.ann0
stage_disk 2960002 Disk.spot

variable [DiskEnv]

theorem disk_ann [Disk.ann.Packed] [UIdx] (i) : (DiskEnv.env i).ann = Disk.ann i :=
  Bus.get_eq (Disk.ann.Packed.eqn i)
theorem disk_ann0 [Disk.ann0.Packed] [UIdx] (i) : (DiskEnv.env i).ann0 = Disk.ann i :=
  Bus.get_eq (Disk.ann0.Packed.eqn i)
theorem disk_spot [Disk.spot.Packed] [UIdx] (i) : (DiskEnv.env i).spot = Disk.spot i :=
  Bus.get_eq (Disk.spot.Packed.eqn i)
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Writer
