module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.CutTilt

/-! The finite tilt strength statistic as the call transform for a cut tilt. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [R.Coherent]

theorem net_cutTilt (A : R.Bundle) (J : CutTilt A.Cut) (x : ℝ) (p : A.Cut) :
    (A.degree + J.degree).net x p =
      A.d p + ((J.map (fun e => (e.1 : ℝ) * rk (e.2 ⊓ p))).sum : ℝ) - (x * rk p : ℝ) := by
  simp only [Degree.net, Degree.add_apply, degree_apply, CutTilt.degree_apply,
    CutTilt.bonus, inf_comm p]

theorem tiltSup_eq_iSup_net (A : R.Bundle) (J : CutTilt A.Cut) (x : ℝ) :
    A.tiltSup J x = ⨆ p, (A.degree + J.degree).net x p :=
  iSup_congr fun p => (A.net_cutTilt J x p).symm

theorem profit_cutTilt (A : R.Bundle) (J : CutTilt A.Cut) (x : ℝ) :
    (A.degree + J.degree).profit x = (A.tiltSup J x).toReal := by
  rw [tiltSup_eq_iSup_net]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
