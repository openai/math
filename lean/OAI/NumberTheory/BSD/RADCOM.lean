module
public import OAI.NumberTheory.BSD.Assembly
import OAI.NumberTheory.BSD.RADCOM.ShortBridge
import OAI.NumberTheory.EllipticRank
import OAI.NumberTheory.BSD.RADCOM.Join.Part24

namespace OAI.NumberTheory.BSD.RADCOM

/-- The rank identity (on the given curve), including existence and uniqueness
of the L-function. -/
public theorem main : MainStatement :=
  Join.MainStatement

/-- The lower bound on the point rank. -/
public theorem lower : Lower :=
  Join.Lower

/-- Vanishing to order at least `m` gives `m` points on that curve
independent modulo torsion. -/
public theorem independent
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ) (hL : EllipticRank.IsLFunction E L)
    (m : ℕ) (hm : (m : ℕ∞) ≤ analyticOrderAt L 1) :
    ∃ P : Fin m → E.toAffine.Point,
      ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 :=
  independent_of_short EllipticRank.upper Join.LowerShort E hE L hL m hm

end OAI.NumberTheory.BSD.RADCOM
