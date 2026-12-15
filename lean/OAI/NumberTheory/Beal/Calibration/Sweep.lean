module

public import OAI.NumberTheory.Beal.Calibration.SweepDefinitions
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.SweepTag
import OAI.NumberTheory.Beal.Calibration.SweepNoise
import OAI.NumberTheory.Beal.SectorTap.Sweep

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open Filter

theorem sweepUpper (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [JetAPI K] (S : WindowPrice.System K) :
    ∀ᶠ g in atTop, SweepUpper K g S.C.cost :=
  SweepData.sweepUpper_of_estimates S
    (SweepData.noiseEstimate K (ProbeCalculus.SectorTap.sweep_entropy K))
    (.of_forall (SweepData.tagEstimate K))

end OAI.NumberTheory.Beal.Calibration
