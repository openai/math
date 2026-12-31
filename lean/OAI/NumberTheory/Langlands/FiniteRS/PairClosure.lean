module

public import OAI.NumberTheory.Langlands.FiniteRS.PairAPI
import OAI.NumberTheory.Langlands.FiniteRS.PairProof.PairBridge
import OAI.NumberTheory.Langlands.FiniteRS.Closure
import OAI.NumberTheory.Langlands.BZ.ClassificationClosure
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.NumberTheory.Langlands.Satake.ClassifyClosure

public section

namespace OAI.NumberTheory.Langlands.FiniteRS

theorem pairTheory : PairTheory := by
  exact @PairProof.assemble BZ.classification theory Satake.classify localTate

end OAI.NumberTheory.Langlands.FiniteRS
