module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchGoal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Branch.Flip
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Quotient

/-!
# Stationary interchange

Use the tree theorem in the comparison argument of `Branch/Flip`.
See `BranchGoal` for scope and overview.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications

public theorem branchLaw : BranchLaw := by
  exact Branch.flip Tree.api

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
