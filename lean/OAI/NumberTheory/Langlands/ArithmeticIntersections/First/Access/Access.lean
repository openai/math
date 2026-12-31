module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.LaunchAPI.LaunchAPI

/-! # Access to a valid narrow screen -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith

class Access : Prop where
  narrow [HaveSun] (o : OrdFrame) (T : PlaceTower) (B : Base) [B.Valid] :
    ∃ (C : GField → ℝ) (N : Sky o.kit B.R) (G : GLift N)
      (S : Sky.Screen B N (narrow o T C)),
      G.Good ∧ N.Mirror ∧ S.Valid Set.univ o.labScale.rate 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
