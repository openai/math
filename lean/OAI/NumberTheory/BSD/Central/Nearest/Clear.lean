module
public import OAI.NumberTheory.BSD.C03.Maps

/-!
# Distance to clear cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Bundle
variable {A : AC}

/-- For neutral `B`, distance to clear cuts. -/
def clearDist (B : A.Bundle) (u : B.Cut) : ℝ :=
  ⨅ v : {v // B.Clear v}, dist v.val u

end OAI.NumberTheory.BSD.AC.Bundle
