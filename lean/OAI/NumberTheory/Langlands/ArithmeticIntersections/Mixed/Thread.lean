module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAssembly.Rig
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Compose

/-!
# Solving the scalar persistence problem given a reservoir at each top field
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

theorem thread [LMS.RevalueAPI.{0}] {B : Base} [B.Regular] [Full B.R]
    [HaveCanSpec] [Avg.HubAPI] [Agg.API] [HubTransferAPI] [HighAPI]
    [TrialProject] [TrialAverage] [TrialTransfer] [Marking.TransportAPI] [Base.ConstPathsAPI]
    (neutrals : ∀ r : ℝ, 0 < r → ∃ X : B.R.Bundle, X.Neutral ∧ X.rank = r)
    {P : Pool B} {T} (g : P.Gathers) (h : P.Inundated T) :
    P.Spools T := by
  obtain ⟨_,hf⟩ := ScalarAssembly.rig h
  exact hf.spools ScalarAssembly.small neutrals g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
