module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Beacon.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Band
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard

/-!
# Dawn opening band

Choice of band for the negative sweep in ADS rattach:
use the deformation of the screen and the angular cap size.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Relay

variable [Request] [Design] [Forecast] [Block] [Beacon] [Grain]

def bandOf : Zones.Band where
  height := Beacon.height
  p := K.real Grain.p

theorem bandOf_ok : bandOf.OK where
  pos := by simpa only [bandOf, map_zero] using K.real_strictMono Grain.pos
  low := (ExactPrice.real Grain.pos.ne').low.mono (Nat.cast_nonneg _)
  crown := ⟨Beacon.heightR, Beacon.good⟩

open AxK

theorem bandOf_isTop [Peaks] [Beacon.Top] {a : Hall K} (hd : a.d = mon 1) (hs : a.s = T.sZ) :
    Relay.IsTop a bandOf.z := by
  intro x _
  have e : bandOf.z x - a.R x + Peaks.peakK (sdir x 2) =
      Peaks.peakK (sdir x 2) - Beacon.height (sdir x) / T.sZ := by
    rw [Zones.Band.z, Hall.R, hs, show Hall.radius x = srad x from rfl,
      show bandOf.height = Beacon.height from rfl,
      show Zones.Band.σ = T.sZ from rfl, sub_div]
    abel
  have mon_one_pow (n : ℕ) : (mon 1)^n = mon (n : ℝ) := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, mon_zero]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mon_add]
  rw [hd, mon_one_pow, e]
  exact Beacon.Top.fits _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
