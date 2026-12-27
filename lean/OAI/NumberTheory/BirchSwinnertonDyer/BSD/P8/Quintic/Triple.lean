module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Counts.Counts

/-!
# Input for both nonvanishing and phase determination
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic

open P6.Three89

public theorem triple : Triple E F0 F1 where
  level := conductorE
  two := (E.an_prime ⟨2, by decide⟩).trans Counts.ap2
  eight n := (twist0.an n).trans (mul_comm ..)
  four n := (twist1.an n).trans (mul_comm ..)
  eleven := by rw [conductorF1]; decide

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic
