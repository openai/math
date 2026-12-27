module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Circle.RoseCalibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SectionFormula

/-!
# Degree from the Gaussian circle

Application to the sample-seed route.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
open Common P4 P5 SampleSeed

namespace Circle

open P3.Potential Filter MeasureTheory Real Rose
open scoped Topology

theorem degree_of_circle (B : Basin) {S : Finset Nat.Primes} (here : rose.Here S)
    (h : Realizes (rose.pot B S) rose.euler.L 0) :
    B.degree (GS.Gm ℚ) = 0 := by
  obtain ⟨hs,hy,he⟩ := (rose.restores_coeff B here Rose.Y (CategoryTheory.Iso.refl _)).picks
  rw [sectionPotential_eq_def] at he
  exact calibrate_rose B hs (he.trans (realizes_gaussian gaussian_reverse h))

end Circle

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
