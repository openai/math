module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.RealizationScreenBands
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # The interval specification in any ordinary display (statement) -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open Arith

class ScreenBandsAPI : Prop where
  bands [HaveSun] {o : OrdFrame} {T : PlaceTower} {B : Base}
      {C : GField → ℝ} {N : Sky o.kit B.R} [B.Valid] (G : GLift N) [G.Good] [N.Mirror]
      (S : Sky.Screen B N (narrow o T C)) (h : S.Valid Set.univ o.labScale.rate 1) :
    ScreenBands S

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
