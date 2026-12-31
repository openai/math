module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRaster
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendPose
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthQDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthResetSensor
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitLocus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthEngineCleanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLF
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFoundryReadPatch

/-!
# Wave contract: probe contribution

For probe illumination we want zero shortfall in the working cylinder;
detector samples reveal frame transport.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

open Fifth ER
@[expose] section
variable [Epoch]

local notation "Ω" => (workV 20)
local notation "Ωw" => (workV 30)

/-- Where the given locus meets the domain for wave output. -/
def waveLocus (d : View K (X 4)) : View K (X 4) :=
  (Ωw).restrict d.has

/-- Common wave contract. -/
structure Payload (V : ℋ TenF) : Prop where
  sup : (Ωw).Bd (-(2*s*z)) V
  band : (Ωw).Band root eps0 (0.1*b) V
  strong : (waveLocus strongView).Null V
  sensor : (View.of K readPatch).Null V

/-- Spacetime differential operator for the contribution of an
album, with its residual (left minus emitted raster). -/
def shortfall [Cur] (a : Album) (v : Fifth.Low) (V : TenF) : TenF :=
  (frozen v.lf).linF (metric v.lf) V - raster a v

def payloadRange : Range TenF :=
  ⟨Payload, fun τ => τ.Agrees Ωw, (Ωw).Plot .arc⟩

def waveArgs : Range TenF :=
  .band Ω 0 0.05 (-b)

/-- Probe contribution. See also `SenseQ` and `SamplePlan`. -/
class QMoves : Prop where
  album : Album.Valid albumQ
  tint : Ev (∀ s ∈ albumQ, s.tint = .Q)
  regular : Regular waveArgs payloadRange waveQ
  solves {h : ℋ TenF} {d : ℋ LowDrive} :
    waveArgs.good h → LowDrive.Good b d →
    (Ω).Null (shortfall albumQ (lowLF h, d) (waveQ h))
  /-- Localized estimate for use on the bus. -/
  bus {h : ℋ TenF} : waveArgs.good h → Clean (K.val ^ (uBudget - 0.061) • h) →
    ∃ w : ℋ TenF, (Ωw).Band root eps0 (-uBudget + 1e6) w ∧
      (waveLocus busView).Null (waveQ h - w) ∧
      (∀ (i : ℋ ℤ) (j : ℋ Probe), (detView i j).Null (waveQ h - w))
  sample_eq : Ev (∀ h i j k, sampleQ h i j k = sensor i j k (waveQ h))

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
