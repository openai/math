module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.Lock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Seal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Lab.Assembly

namespace OAI.NumberTheory.BirchSwinnertonDyer

/-- Arithmetic gates for the H calibration.

`OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cal.canForge` gives low-height Laurent matrices
for an open Galois subgroup. Applying a subgroup element to the coefficients and
evaluating on a small circle approximates the corresponding certified gates. -/
public theorem BSD.Ad.Cal.canForge : BSD.Ad.Cal.CanForge := by
  exact BSD.Ad.Door.Lab.canJump.canForge

end OAI.NumberTheory.BirchSwinnertonDyer
