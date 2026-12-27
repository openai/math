module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Circle.CircleImpl

/-!
# Degree from the Gaussian circle

Given analytic identification of the circle's potential, compare
at zero. Common to several proof paths.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
open Common P4 P5 SampleSeed

theorem degree_of_circle (B : Basin) {S : Finset Nat.Primes} (here : rose.Here S)
    (h : Realizes (rose.pot B S) rose.euler.L 0) :
    B.degree (GS.Gm ℚ) = 0 := by
  exact Circle.degree_of_circle B here h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
