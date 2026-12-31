module

public import OAI.NumberTheory.Langlands.ED.AnomalyDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SkewOp

/-!
# The ambient skew operator

For fc:probes:independent etc (Paper 2). From `homega` on horizontal
families, we extend to a skew form on the ambient height space; this is
bounded and thus given by an operator. This file: total definitions;
correctness for valid data will follow.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections FundamentalCurve.Renewal

variable [Division] {R : Arith} (s : Scalar R)

/-- Skew pairing between marks from two horizontal families. -/
def skewPair {d e : Type} [Fintype d] [Fintype e]
    (A : Diagram d R.B) (B : Diagram e R.B)
    (x : d → ℂ) (y : e → ℂ) : ℂ :=
  s.homega (cross s.target A B) (leftRow x) (rightRow y)

/-- Characterization of the skew operator on height. -/
def IsSkew (k : SkewOp s.H) : Prop :=
  ∀ ⦃d e : Type⦄ [Fintype d] [Fintype e] ⦃A : Diagram d R.B⦄ ⦃B : Diagram e R.B⦄,
    s.Horizontal A → s.Horizontal B →
      ∀ x y, k.omega (s.vec A x) (s.vec B y) = s.skewPair A B x y

/-- The ambient skew operator. -/
def skew : SkewOp s.H :=
  open Classical in
  if h : ∃ k, s.IsSkew k then h.choose else
    ⟨0, by simp, by simp⟩

/-- The skew form Ω on ambient height, complex bilinear. -/
def omega : s.H →L[ℂ] s.H →L[ℂ] ℂ := s.skew.omega

/-- Evaluating by operator J. -/
theorem omega_apply (x y : s.H) :
    s.omega x y = inner ℂ (s.skew.J x) y := rfl

end OAI.NumberTheory.Langlands.ED.Scalar
