module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Slope
public import OAI.NumberTheory.Langlands.Degree.HNAlgebra
public import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Slope change under twist
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R]

theorem degree_twist (A : R.Bundle) (D : R.Twist) :
    (A.twist D).degree = A.degree + Degree.flat D.deg := by
  ext X
  exact A.d_twist D X

theorem hn_twist (A : R.Bundle) (D : R.Twist) :
    (A.twist D).hn = A.hn.addConst D.deg := by
  unfold hn
  rw [degree_twist, Degree.hn_add_flat]

variable {A B : R.Bundle} {D : R.Twist} {f : Mor A.gen B.gen}

theorem Budget.net_exchange (hf : A.Budget B f D) (t : ℝ) (X : A.Cut) (Y : B.Cut) :
    A.degree.net t X + B.degree.net (t - D.deg) Y ≤
    B.degree.net (t - D.deg) (f.push X ⊔ Y) + A.degree.net t (X ⊓ f.pull Y) := by
  have h := Integral.net_exchange hf t X Y
  rw [degree_twist, Degree.net_add_flat, Degree.net_add_flat] at h
  exact h

theorem Budget.hn (hf : A.Budget B f D) (t : ℝ) :
    f.push (A.hn.ge t) ≤ B.hn.ge (t - D.deg) := by
  have h := Integral.hn hf t
  rw [hn_twist, Score.ge_addConst] at h
  exact h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
