module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Impression
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ink
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ink

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable {C : Context} {X Y : Ribbon}

lemma imprint_iff {m : Pen C X Y} {φ} : Imprint m φ ↔ BWrites m φ := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
