module
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinSettings
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundrySensor

/-!
# Slow feedback of log scale

See EResolver.1 and ECouple.7. A small negative-feedback scale channel
handles a neutral amplitude mode in the slot resolver. It reads the slow
metric on a clear patch, calibrated to the station response to a scalar
amplitude change. It feeds back an increase of *minus* log scale, i.e.
a contribution to the effective `z` input `− M ⋅ (bump with integral one)`.

The choice of sensor is separate from the cadence of changes of scale.
`lawPlus` also provides the external-input version on the wedge.
All epochs below use clock blocks from `i ⋅ Δ` to `(i+1) ⋅ Δ`, not packet
launch times.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER

variable [Epoch]

@[expose] public section

/-- Feedback strength. -/
def scaleFee : ℋ ℝ := K.val ^ (-0.01 : ℝ)

/-- Contribution to log scale on one block. -/
def scaleNegStep (t : ℝ) : ℝ :=
  -Real.smoothTransition (10 * (t - Δ + 0.5))

/-- Timestamp for reading after sensing and before actuation. -/
def scaleStamp (i : ℤ) : ℝ :=
  mark i + (Δ - 0.75)

/-- Feedback of log scale, signed for negative amplitude feedback. -/
def scaleCh : ℋ (Channel IdS ℝ) :=
  { sensor := (-scaleFee) • ampSensor
    act := fun x => scaleNegStep (x 0) }

/-- Feedback coefficient. -/
def scaleCoeff [Cur] (g : TenF) (i : ℤ) : ℝ :=
  scaleCh.read (shift (mark i) g)

/-- Contribution to `z₀` given external coefficients. -/
def scaleZ (M : ℤ → ℝ) (t : ℝ) : ℝ :=
  let i := ⌊t / Δ⌋
  M i * deriv scaleNegStep (t - mark i)

/-- Compensator in log scale to neutralize the nominal feedback, whose
coefficient is assumed to be `c` at every epoch. -/
def scaleBias (c : ℝ) (t : ℝ) : ℝ :=
  let i := ⌊t / Δ⌋
  c * (i - scaleNegStep (t - mark i))

/-- Contribution to auxiliary input. -/
def scaleAux (M : ℤ → ℝ) (x : X 4) : Aux ℝ :=
  Raw.aux (X.cons (scaleZ M (x 0)) 0) 0 0 0

/-- Add external scales to the law (no cosmological constant change). -/
def lawPlus (L : Law) (M : ℤ → ℝ) : Law :=
  { L with base := { L.base with a := L.base.a + scaleAux M } }

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
