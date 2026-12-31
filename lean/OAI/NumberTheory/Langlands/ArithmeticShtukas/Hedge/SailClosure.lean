module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Sail
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.SailProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelClosureArtin
import OAI.NumberTheory.Langlands.FundamentalCurve.SingleLevelActionAPI.KernelClosure

/-!
# Sail
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

theorem sail : Sail := by
  have := SingleLevelActionAPI.proved
  have := EvalSimplex.proved
  have := TangentAPI.proved
  have := HaveCanSpec.proved
  have := scalarLevelAPI
  exact ⟨fun d => exists_aligned_cover d, fun d => aligned_level d⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
