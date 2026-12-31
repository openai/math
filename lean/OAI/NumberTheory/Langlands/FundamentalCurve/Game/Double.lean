module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Marks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Graph

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open Sites Context

variable {k : Type} [Field k] {G : Ground} (g : Game G k)

abbrev stack (c : Context G.Z) := (g.stage c).stack
abbrev origin (c : Context G.Z) := (g.stage c).origin

/-- Binary graph orders on a stack, for a specified clustering.
Total definition as for the unary marking. -/
def double (p : Setoid (Fin 2)) : Marks G.Z (g.stack (two G.Z p)) where
  ord b := (g.stage _).stackEq (g.graphIdeal p b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
