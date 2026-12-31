module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitLocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineClearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch

/-!
# Space reserved for the probes and sensors

Clearances between the actual probes and selected regions,
taking into account the cuts at detectors.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth

variable [Epoch]

/-- Probe tube avoids other detectors and the strong region.
It also avoids the whole bus away from detection time. -/
structure ProbeSpace (P : ℋ Probe) (i : ℋ ℤ) (t : ℋ ℝ) (x : ℋ (X 4)) : Prop where
  det (k : ℋ ℤ) (Q : ℋ Probe) :
    (detView k Q).has x → Ev (k = i + probeLag ∧ Q = P)
  fir : Ev (x ∉ readPatch)
  bus : busView.has x → ¬ K.Lo 0 (t - probeEnd)
  strong : ¬ strongView.has x

class SensorSpace : Prop where
  clear {k : ℋ ℤ} {Q : ℋ Probe} {x : ℋ (X 4)} :
    (detView k Q).has x → ClearIn x ∧ Ev (x ∈ work 20)
  det (k : ℋ ℤ) (Q : ℋ Probe) (x : ℋ (X 4)) :
    (detView k Q).has x →
    ∀ (b : ℋ Bool) (i : ℋ ℤ), K.Lo 0 (X.tail (toPrint b i x))
  away {x : ℋ (X 4)} :
    strongView.has x ∨ busView.has x ∨ Ev (x ∈ readPatch) →
    ∀ (b : ℋ Bool) (i : ℋ ℤ), K.Lo 0 (X.tail (toPrint b i x))
  probe (P : ℋ Probe) (i : ℋ ℤ) (t : ℋ ℝ) (x : ℋ (X 4)) :
    Ev (t ∈ probeWindow P) →
    K.Bd (-a) (toPrint false i x - Ray.event t (probeRay P t)) →
    ProbeSpace P i t x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
