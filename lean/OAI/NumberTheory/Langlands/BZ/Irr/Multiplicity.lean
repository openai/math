module

public import OAI.NumberTheory.Langlands.BZ.Occurs

/-!
# Multiplicity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

namespace Irr

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

open scoped Classical in
/-- Jordan–Hölder multiplicity (assuming finite length). -/
def multiplicity (x : Irr K) (π : SmRep (MGL n K)) : ℕ :=
  (constituents π).count x

lemma multiplicity_eq_count [DecidableEq (Irr K)] (x : Irr K) (π : SmRep (MGL n K)) :
    x.multiplicity π = (constituents π).count x := by
  rw [multiplicity]
  congr!

end Irr

end OAI.NumberTheory.Langlands.BZ
