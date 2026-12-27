module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.StrokeBleach
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Manufacture

/-! # Canonical bleaching -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
variable {Y : Primary} (B : Marking Y) (C : Context) (p : Nat.Primes)

noncomputable def bleach : B.Formula C p := by
  exact B.pigment C p

lemma bright : Bright (B.bleach C p) := by
  exact B.bright_pigment C p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking
