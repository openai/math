module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile.Ring
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Residue
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cyc.Regular

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
open Common.Hodge

variable {p : Nat.Primes} (h : EdgeProfile p)

/-- Agreement on residue Witt constants. -/
lemma xy_wk0 (a : Wk0 p) : h.x (algebraMap _ _ a) = h.y (algebraMap _ _ a) :=
  Cyc.xy_wk0 h a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.EdgeProfile
