module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Printable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.ComponentGauge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw
public import OAI.NumberTheory.Langlands.Valid

/-! Properties of horizontal translation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections

variable {B : Base} {G : Type} [Finite G] {w : ℝ}
  (H : HB B.R w) (S : SectorRay B G)

structure HB.Translation (c : ℝ) : Prop extends H.TwistLaw S c where
  integral_head (t) : (H.twist S c).Integral (H.twist S c) (H.head t)
  integral_rot (ζ) : (H.twist S c).Integral (H.twist S c) (H.rot ζ)
  mirror {q : Nat.Primes} : q ≠ S.r → (B.prime q).Mirror (H.twist S c) H.E (.refl _)

class TwistAPI : Prop where
  translation {B : Base} [B.Valid] {G : Type} [Finite G] {w : ℝ}
    {H : HB B.R w} {S : SectorRay B G} :
    H.Law → S.Good → ∀ c, H.Translation S c

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
