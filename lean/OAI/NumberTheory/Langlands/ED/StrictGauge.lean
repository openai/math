module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BundleStrict
public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterForm
public import OAI.NumberTheory.Langlands.DiffusePencil
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Strict gauges
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED
@[expose] public section
open ArithmeticIntersections FundamentalCurve Division
open scoped Ac

variable [Division] {R : Arith} {k : Type} [Field k] [Algebra K0 k]
variable {d : Type} [Fintype d] {A : Diagram d R.B} {X : R.Bundle}

/-- Strict gauge: compares lattices by arrows good at every point. -/
def Gauge.Strict (g : Gauge A X) : Prop :=
  ∀ W, Arith.Bundle.StrictIso (A W) X (g.e W)

namespace Scalar

/-- Strict framing API: attach a diffuse spectator. Any prescribed
strict width-zero compression then extends to a strict framing. -/
def StrictFraming (s : Scalar R) (u : k →+* R.k) : Prop :=
  ∀ {d} [Fintype d] {A : Diagram d R.B}, s.Horizontal A →
    ∀ {Z : R.B} {t : Mor Z Z}, t.Diffuse →
    ∀ {X : R.Bundle} {i : IsoA (R.gen (A 0 ⊗ₒ Z)) X.gen},
      Arith.Bundle.StrictIso (A 0 ⊗ₒ Z) X i →
    ∃ (g : Gauge (A.post (tRight Z)) X) (B : CommAlgCat.{0} k)
      (ρ : B →ₐ[k] R.End u X.gen) (p : Framed k d B),
      g.e 0 = i ∧ g.Strict ∧ g.Reads p (fun b => KEnd.hom (ρ b)) ∧
      Function.Injective ρ ∧ (∀ b, X.Strict X (KEnd.hom (ρ b))) ∧
      ∃ z : B, KEnd.hom (ρ z) = i.inv ≫ₐ R.gen.map (A 0 ◁ₐ t) ≫ₐ i.hom ∧
        ∀ W x, IsUnit (p.eval (sqS W x) + z * p.eval (sqT W x))

end Scalar
end
end OAI.NumberTheory.Langlands.ED
