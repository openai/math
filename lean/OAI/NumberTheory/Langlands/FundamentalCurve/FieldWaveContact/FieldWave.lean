module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave

/-!
# Field wave-contact formula
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve
open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Wave K]

/-- The field wave is assembled from local contacts. See P2, fc:contact:local. -/
class FieldWaveContact : Prop where
  lambda_eq_sum {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    (P : ∀ v : Place F, Prolong K ι v) :
    TimeGroup.lambda (Wave.omegaSub (KF K ι)) =
      Measure.sum (fun v => TimeGroup.conjAvg (P v).fieldContact)

