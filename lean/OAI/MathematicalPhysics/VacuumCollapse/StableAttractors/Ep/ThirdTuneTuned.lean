module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneActual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitReading -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeUncutNice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tune.SoftFix

-- internal

/-!
# Selected tuning parameters

Dependency: downstream of the **definitions** of the optical readings,
hence downstream of e.g. lens plans, uncut host, and actual sills.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
noncomputable section

variable [Epoch]

private def readScale : ℋ (Knob → ReadKnob) := /-impl-/
  fun k i => readGain⁻¹ •
    Gate.read gateD (ER.tensor (gHostNiceOn k)) (sillOn k i).x

private def adjust : ℋ (Knob → Knob) := /-impl-/
  fun k => k - (txReading k, readScale k)

/-- Final choice of knobs. Seeks a (convexified) fixed point of "subtract
the normalized readings"; also enforces the trial norm bound unconditionally.
At this point the selection is purely syntactic: success only proved downstream. -/
public def tuned : ℋ Knob := /-impl-/
  let t := Tune.softFix (Metric.closedBall 0 1) adjust
  if ‖t‖ ≤ 1 then t else 0

public theorem tuned_norm [Cur] : ‖tuned‖ ≤ 1 := /-impl-/ by
  unfold tuned
  dsimp only
  split
  · assumption
  · rw [norm_zero]; exact zero_le_one

/-- Final gate chart (epoch zero). -/
@[expose] public def sill : ℋ (Addr → Sill) := sillOn tuned

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
