module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.FramesAPI
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single

/-! # Calibration law on bundle meters -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections FundamentalCurve Forms

variable [Division] {k : Type} [Field k] [Algebra K0 k] [Points k] [Points.FramesAPI k]
variable {R : Arith}

/-- Exact price rule comparing the physical height and the Gram of a family. -/
def Calibration (s : Scalar R) (t : k →+* R.k) : Prop :=
  ∀ {d : Type} [Fintype d] {A : Diagram d R.B} {X : R.Bundle}
    {B : CommAlgCat.{0} k} {p : Framed k d B} {ρ : B →ₐ[k] R.End t X.gen},
    s.Horizontal A → (X.meter t).Rational ρ →
    Presents A X p (fun a => KEnd.hom (ρ a)) →
    ∀ x, (X.meter t).q ρ (p.phi x) =
      (gram A (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x)).re

end OAI.NumberTheory.Langlands.ED.Scalar
