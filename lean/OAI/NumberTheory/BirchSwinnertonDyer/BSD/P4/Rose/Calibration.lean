module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Potential
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.CalibrationImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.HighOn.Activation

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

public theorem calibrated (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S) :
    Calibrated B hs := by
  have := HighOn.enabled; exact calibratedImpl B hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose
