module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB

/-!
# Translating the horizontal axis

Frame sectors described by actual places splitting the prime. Define a
form with monomial shifts, using upper and lower bounds on intervals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp

open ArithmeticIntersections Arith

/-- Sector data for the translation. -/
structure SectorRay (B : Base) (G : Type) where
  r : Nat.Primes
  v : G → B.R.Place
  δ : G → ℝ

variable {B : Base} {G : Type} [Finite G] {w : ℝ} (H : HB B.R w)
  (S : SectorRay B G)

/-- The prime place splits into sector places with equal weight. -/
structure SectorRay.Good : Prop where
  groups : (B.prime S.r).Groups S.v
  weight (i) : (S.v i).weight = 1 / Nat.card G
  inj : Function.Injective S.δ
  balance [Fintype G] : ∑ i, S.δ i = 0

def SectorRay.fee (c z : ℝ) (i : G) : ℝ := c * S.δ i * z

namespace HB

variable (c : ℝ)

/-- The horizontal translation enlarges each monomial block according
to the sector-wise fees of its weight interval. -/
structure Gauge (L : Form H.E.gen) : Prop where
  lower (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    (manyPath S.v (S.fee c a ⊓ S.fee c b) +ᵥ H.E.form).Integral L (H.slice a b)
  upper (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    L.Integral (manyPath S.v (S.fee c a ⊔ S.fee c b) +ᵥ H.E.form) (H.slice a b)

/-- Translation (form). -/
def gaugeForm : Form H.E.gen :=
  open Classical in if h : ∃ L, H.Gauge S c L then h.choose else H.E.form

/-- Translation (bundle). -/
@[implicit_reducible]
def twist : B.R.Bundle := (H.gaugeForm S c).rep

/-- Properties used in the comparison argument. -/
structure TwistLaw : Prop where
  gauge : H.Gauge S c (H.twist S c).form
  neutral : (H.twist S c).Neutral

end HB

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
