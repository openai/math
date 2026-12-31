module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQUnit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthRefTime
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthQAimDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSenseDisc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineReset

/-!
# Measurement by dark probes

This includes both rough and sharp analytic
guarantees on the detector outputs, and measurement strength from
triple and edge probes respectively. For the theorem `senseQ`
see `Q.API`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open ER Fifth

variable [Epoch]

/-- Detector outputs on the rough input box and on sharp inputs.
In arrival epoch indexing (`sampleQ`), and also in launch/session
indexing on rescaled sharp inputs (`unitSample`).
-/
class SenseQ : Prop where
  bd {h : ℋ TenF} :
    (workV 20).Band 0 1 (-10) h → (i : ℋ ℤ) →
      K.Bd 1e6 (sampleQ h i)
  plot {h : ℋ (ℝ → TenF)} :
    (∀ t : ℋ ℝ, K.Bd 0 t → (workV 20).Band 0 1 (-10) (h t)) →
      (workV 20).Plot .arc h →
      (i : ℋ ℤ) → K.Plot .arc (fun t => sampleQ (h t) i)
  sync {τ : RefTime} {h h' : ℋ TenF} :
    (workV 20).Band 0 1 (-10) h →
      (workV 20).Band 0 1 (-10) h' →
      τ.Agrees (workV 20) h h' →
      τ.Sync (sampleQ h) (sampleQ h')

  /-- On sharp tests (magnification by `K^(uBudget − 0.061)` clean), readings are small. -/
  sharp {h : ℋ TenF} :
    SharpTest h → (i : ℋ ℤ) → K.Bd (-uBudget + 1e6) (sampleQ h i)
  unit {h : ℋ TenF} :
    Clean h → (i : ℋ ℤ) → K.Bd 1e6 (unitSample h i)
  add {h h' : ℋ TenF} :
    Clean h → Clean h' → (i : ℋ ℤ) →
      K.Bd (-0.46) (unitSample (h + h') i - (unitSample h i + unitSample h' i))
  smul {h : ℋ TenF} {c : ℋ ℝ} :
    Clean h → K.Bd 0 c → (i : ℋ ℤ) →
      K.Bd (-0.46) (unitSample (c • h) i - c • unitSample h i)

  /-- Triple experiment: small readings imply control of discrepancy differences. -/
  triple (i : ℋ ℤ) (h : ℋ TenF) :
    Clean h → K.Bd (-0.45) (unitSample h i) →
      ∀ e : ℝ, -0.44 ≤ e → e ≤ 10 → SZ e i (linLowLF h) →
        ∀ P : Probe, P.trip = true →
          K.Bd (max (e - 0.02*q) (-0.448))
            ((aimQ P false).disc i (linLowLF h) 0 -
             (aimQ P false).disc i (linLowLF h) 1)

  /-- Edge experiment: control the frame gap across one epoch. -/
  edge (i : ℋ ℤ) (h : ℋ TenF) :
    Clean h → K.Bd (-0.45) (unitSample h i) →
      SZ (-0.44) i (linLowLF h) →
      SZ (-0.44) (i - 1) (linLowLF h) →
      K.Bd (-0.42) (frameGap h i)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
