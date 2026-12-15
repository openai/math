module

public import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.SpectralBound.WarmComparisons
import OAI.NumberTheory.Beal.SpectralBound.GlobalEstimate
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowPrice.Existence
import OAI.NumberTheory.Beal.NeutralSubstitution
import OAI.NumberTheory.Beal.PrimeEstimate.Main
import OAI.NumberTheory.Beal.JetBounds.LocalJets
import OAI.NumberTheory.Beal.Calibration.Calibrate

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Spectral

public theorem inequality : SpectralInequality := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := Jets.jets K
  have h := SpectralBound.source P s (NeutralSubstitution.rule PrimeEstimate.result P s)
  exact SpectralBound.bound PrimeEstimate.result h (Calibration.calibrate s P)

end OAI.NumberTheory.Beal.Spectral
