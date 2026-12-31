module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Shine
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Rows

/-! Numerical constraints in the comparison. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Cable
open scoped Ac
variable {B : Base} {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L}

namespace Dial



structure Offer (t : Dial) (σ : Shirt Y G) (p q : Nat.Primes) (mesh : ℝ)
    (s : Spin) (hi C : ℝ) where
  I : Box L
  mass : σ.mass I = C / s.massInv
  next : s.d*(s.A:ℝ) ≤ I.band.lower
  span : I.band.upper ≤ 3*I.band.lower
  n : ℕ
  W : ℝ
  finish : n*t.step = W
  last : 2*t.pad s hi + σ.mass I < W

  x : ℝ
  xp : 0 < x
  sx : x ≤ s.A
  tiny : x+x ≤ 3/s.u^10
  d : ℝ
  h : ℝ
  bins : ℕ
  bz : 0 < bins
  pace : h = I.band.upper*I.age/bins
  thin : I.band.upper * (s.d * stride s.k t.n) < h
  price : I.band.upper * (4*(C*s.u^11)) ≤ t.price * (d/2)
  slack : I.band.upper*I.age + 2*d ≤ x
  step : 2*h ≤ d
  fat : s.d * ((s.A:ℝ)/2^s.k) < d

  width : ℝ
  η : ℝ
  wp : 0 < width
  wide : 1 + s.A/I.band.lower < width
  nz : 0 ≤ η
  excess : width^s.d ≤ 1+η

  budget : ℝ
  rows : Rows I
  safe i : s.T ≤ (rows.box i).lowerDepth p (C*(2*s.T))
  err : ℝ
  ez : 0 ≤ err
  pay i :
    let K := rows.box i
    K.upperDepth q W - K.lowerDepth q W + K.band.lower *
      (σ.mass I + t.step + K.age*logPrime p) ≤ err
  total i : (rows.box i).band.lower *
    (C*s.u^4 + 1/s.u^8 * (4*(C*s.u^11)) + W*(η+4/bins)) + err ≤ budget

  limit : 2*(σ.quote I s.d s.A x 3 mesh + budget)/s.T + t.step/(σ.mass I) ≤ 1/s.u

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
