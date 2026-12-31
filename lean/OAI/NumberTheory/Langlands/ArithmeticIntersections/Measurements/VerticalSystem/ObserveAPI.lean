module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.VerticalSystem.TestableAPI

/-!
# Observations for digit tests

Use with regular digit coefficients: each observation is of a coefficient
at a stage modulo p. Test a possibly unbounded profile. It's enough for the
excess over an included record's baseline to be integrable.

Thus this can test packages of rows as in digit packets: use for each test
along with the common baseline record; testability is stable under products.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped RealInnerProductSpace

namespace VerticalSystem

class ObserveAPI [semiOutParam VerticalSystem] : Prop where
  testable_digit {p : ℕ} [Fact p.Prime] {N : Type} [Nontrivial N] {c : LocalScene p N}
      {R : Template.Reserve c.frame c.reader} (h : Compatible c R)
      {X α : Type} [Finite X] (a : Apt N) (v : Plane) (k : ℕ) (y : α → X → AinfC p)
      {f} (hf : IsDepth f) (hi : Integrable (fun q => (f q - ⟪v,q⟫⁺)⁺) (Λ Plane))
      {allow : Set (α → QpBar p → Prop)}
      (hy : ∀ (i : X), ∀ j < k, ∀ n : ℕ,
        (fun z t => ‖algebraMap _ _ t - ((y z i).coeff j).val.val n‖ ≤ (p : ℝ)⁻¹) ∈ allow) :
    R.Testable allow (fun z =>
      (c.D.record (a.site v) id ⊔ c.test a 0 (Reading.digit k (y z)) f).val)

alias Compatible.testable_digit := ObserveAPI.testable_digit

end VerticalSystem
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
