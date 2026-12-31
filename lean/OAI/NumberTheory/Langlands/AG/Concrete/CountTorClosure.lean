module

public import OAI.NumberTheory.Langlands.AG.ChowRat.CountTor
public import OAI.NumberTheory.Langlands.AG.BuildModel
import OAI.NumberTheory.Langlands.AG.Concrete.VouchClosure

/-!
# Counting diagonal Tors: closure
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Concrete

theorem countTor (k : Type) [Field k] [ChowField k] : ChowRat.CountTor k := by
  obtain ⟨_, A, _, _, _, _, _, _⟩ := anchorVouched k
  exact ChowRat.CountTor.holds A (anchorReads k).1

end OAI.NumberTheory.Langlands.AG.Concrete
