module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
public import OAI.NumberTheory.Langlands.RankPP.RankComplete
public import OAI.NumberTheory.Langlands.DegreeTensorDefs

/-!
Fullness criterion for a pricing, suited to deriving the tensor-compatible
degree properties needed by the arithmetic envelope.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing

variable {C : Ac} [Tensor C] {S : Symbols C} {W : WireSys C} [W.Complete]
  (P : Pricing S W) {A B : C}

/-- Degree with cut tilt added. -/
abbrev tilt (x : S.sym A) (J : CutTilt (W.pred A)) : Degree (W.pred A) :=
  P.degree x + J.degree

/-- Upper bound by convolution after cylinder tilts. -/
def Upper (x : S.sym A) (y : S.sym B)
    (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B)) : Prop :=
  Degree.CallUpper (P.tilt x J) (P.tilt y K) (P.tilt (S.tensor x y)
    (J.refMap (W.ten.cyl B) ++ K.refMap (W.ten.lcyl A)))

/-- A full pricing uses an independent system, with rational cuts dense,
and convolution upper bound after arbitrary rational cut tilts.
This last condition is exactly the upper bound in `IndepPair.Reverse`. -/
structure Full : Prop where
  independent : W.Independent
  denseRat : P.DenseRat
  upper {A B : C} (x : S.sym A) (y : S.sym B)
    (J : CutTilt (W.pred A)) (K : CutTilt (W.pred B)) :
    J.Uses P.Rational → K.Uses P.Rational → P.Upper x y J K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing
