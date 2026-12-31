module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# A simple environment requirement of the arena

The directional aperture remains sufficiently large compared
to the world scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo

set_option autoImplicit false

@[expose] public section

open Ultra ZoomCalc Stage

variable [Request] [Design] [Forecast] [Block] [Aperture]

def enoughAperture : EnvTest := fun p =>
  letI := p.world
  d ≤ if p.lane = .main then Aperture.eta else Aperture.slow

stage_ok enoughAperture

variable [Aperture.Valid]

theorem enough_aperture (l : Lane) :
    Ev (d ≤ if l = .main then Aperture.eta else Aperture.slow) := by
  filter_upwards [Aperture.Valid.bounds] with i h
  have hl := neg_pos.mpr (Real.log_neg d_pos d_lt_one)
  have hd : d ≤ 1 / (-Real.log d) := by
    rw [le_div_iff₀ hl, mul_comm, ← le_div_iff₀ d_pos, one_div, ← Real.log_inv]
    exact (Real.log_le_sub_one_of_pos (inv_pos.mpr d_pos)).trans (sub_le_self _ zero_le_one)
  split
  · exact hd.trans (h.1.trans h.2)
  · exact hd.trans h.1

variable [Script] [Play]

theorem enough_main [MainEnv] : enoughAperture.Main where
  done := (enough_aperture .main).mono (fun h _ _ => h)

theorem enough_disk [DiskEnv] : enoughAperture.Disk where
  done i := (enough_aperture (.disk i)).mono (fun h _ _ => h)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Silo.enough_main SmoothBranching.ADS.Ext.Silo.enough_disk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo
