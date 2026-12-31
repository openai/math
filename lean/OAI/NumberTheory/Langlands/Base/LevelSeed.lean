module

public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.NeutralSeed
public import OAI.NumberTheory.Langlands.Valid
import OAI.NumberTheory.Langlands.Base.Good
import OAI.NumberTheory.Langlands.SeparationOp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.Results
import OAI.NumberTheory.Langlands.Separation.NormalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed.UniformSeed.OfScalarSeed

/-! # Uniform seed flags on the neutral categories, both orientations -/

namespace OAI.NumberTheory.Langlands.Base

open ArithmeticIntersections

public theorem seed_both :
    ∃ c : ℝ, 0 < c ∧ ∃ d : ℕ, ∀ (B : Base) [B.Valid],
      NeutralSeed B.R.N c d ∧ NeutralSeed B.R.N.op c d := by
  have := ScalarSeed.results.{0}
  obtain ⟨c,hc,d,h⟩ :=
    (ScalarSeed.Results.seed Separation.normalAPI.{0}.1).neutralSeed
  refine ⟨c,hc,d, ?_⟩
  intro B _
  obtain ⟨_,g⟩ := Valid.exists_good (B := B)
  have := g.separatesAbove.complete
  exact ⟨h _ B.separating, h _ B.separating.op⟩

end OAI.NumberTheory.Langlands.Base
