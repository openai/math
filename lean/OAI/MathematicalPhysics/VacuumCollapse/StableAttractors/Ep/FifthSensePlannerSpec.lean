module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSensePlanner
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSenseSZ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlanGain

/-!
# Planner guarantees

Sharp inputs are clean after scaling by `planGain`. We get

* approximate sample cancellation in normalized units:
  after subtracting planner columns according to the sample,
  the residual variation has little effect on the printer (`SZ`);
* estimation of frame gaps directly, at actual scale.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth.Sense ER

variable [Epoch]

/-- Slightly reduced magnification for cancellation tests. Pays for
the possible size of planner coefficients on the normalized class. -/
@[expose] def cancelGain : ℋ ℝ := K.val ^ (-0.001 : ℝ) * planGain

@[expose] def planResid [Cur] (h : TenF) (y : Pack) : TenF :=
  cancelGain • (h - ∑ i, planRead y i • planBasis i)

/-- Successful cancellation: the sample reconstructs the input modulo
a small clean error enjoying SZ. See also the two uses of
`Cancellation.reconstruct`: frame gap estimate and P launch accuracy. -/
structure Cancellation (h : ℋ TenF) (y : ℋ Pack) : Prop where
  coeff : K.Bd (-uBudget+0.062) (planRead y)
  clean : Clean (planResid h y)
  sz : SZ (-0.44) 0 (linLowLF (planResid h y))

/-- Planner guarantees. -/
class SamplePlan : Prop where
  clean (i : Fifth.Sense.Cell) : Clean (planBasis i)
  read_bd : K.Bd 0.451 planRead
  cancel {h : ℋ TenF} (hh : SharpTest h) {y : ℋ Pack}
      (hy : K.Negl (samplePair (sampleQ h) 0 - y)) :
    Cancellation h y
  hat_bd : K.Bd 100 gHat
  estimate {h : ℋ TenF} (hh : SharpTest h) (i : ℋ ℤ) :
    K.Bd (-uBudget-0.30) (gHat (samplePair (sampleQ h) i) - frameGap h i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
