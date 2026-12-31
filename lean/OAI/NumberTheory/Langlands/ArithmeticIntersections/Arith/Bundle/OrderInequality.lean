module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-! The order inequality (P5 `pulse:order`), without evaluations. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
open scoped Ac

variable {R : Arith} [R.Coherent] [R.Excess]
  {ι : Type*} {v : ι → R.Place}
  (A B : R.Bundle)

/-- Order inequality for the restriction of an integral arrow to a rational cut.
Taking the top cut gives `order_inequality`. -/
theorem order_cut
    (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ)
    (f : Mor A.obj B.obj) {X : A.Cut} (hx : A.Rational X) (x y : ℝ) :
    (x - y + ∑ i ∈ t, (v i).weight * width (a i) (b i)) *
        R.rank ((A.map B f).push X).obj ≤
    (A.dPlus x - ((A.d X).toReal - x * R.rank X.obj)) + B.dPlus y +
      ∑ i ∈ t, (v i).weight * (v i).len
        ((((v i).reduce (a i) (b i)).map f).push ((s i).sp (a i) (b i) A X)).obj := by
  have d := sum_weight_mul_excessMap_le h s t a b f hx B.rational_bot
  have e := R.rank_exchange (A.map B f) X ⊥
  have net (V : R.Bundle) (z) {Y} (hy : V.Rational Y) :
      (V.d Y).toReal - z * R.rank Y.obj ≤ V.dPlus z := by
    apply EReal.coe_le_coe_iff.mp
    rw [EReal.coe_sub, hy.d_eq, EReal.toReal_coe, ← hy.d_eq]
    exact V.net_le_dPlus z Y
  have B₁ := net B y (hx.push B f)
  have A₁ := net A x (hx.inf (B.rational_bot.pull A f))
  have hb : R.rank (⊥ : B.Cut).obj = 0 := by
    change Ranked.rk (⊥ : B.Cut) = _
    simp
  rw [hb, add_zero] at e
  simp [Specialization.excessMap_eq, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
    ← Finset.sum_mul] at d A₁ e
  linarith [congrArg (x * ·) e]

/-- The order inequality. -/
theorem order_inequality
    (h : Pairwise fun i j => (v i).Coprime (v j))
    (s : ∀ i, Specialization (v i)) [∀ i, (s i).Good]
    (t : Finset ι) (a b : ι → ℝ)
    (f : Mor A.obj B.obj) (x y : ℝ) :
    (x - y + ∑ i ∈ t, (v i).weight * width (a i) (b i)) *
        R.rank (A.map B f).range.obj ≤
    A.dNeg x + B.dPlus y +
      ∑ i ∈ t, (v i).weight * (v i).len
        (((v i).reduce (a i) (b i)).map f).range.obj := by
  have e : R.rank (⊤ : A.Cut).obj = A.rank := by
    change Ranked.rk (⊤ : A.Cut) = _
    simp
    rfl
  simpa [dNeg, e] using A.order_cut B h s t a b f A.rational_top x y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
