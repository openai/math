module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistRules

/-!
# Pairing twists through passages: closure
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter


theorem pairTwistAPI : PairTwistAPI := by
  exact ⟨Passage.has_pairTwistRules⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
