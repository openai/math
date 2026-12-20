module

public import OAI.NumberTheory.HeckeWeil.T.Sum

public section

namespace OAI.NumberTheory.HeckeWeil.Prism

open OAI.NumberTheory.Transcendence.Tensor T Real MeasureTheory ProbabilityTheory

/-- Uniform bound for the error in the Gaussian displacement formula, in call metric. -/
class WireAPI : Prop where
  vol_sub_call :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (R : Type) [Finite R] [Nonempty R]
      {K : Type} [Field K] {t : Tariff K}, ¬ t.arch →
      ∀ (P : Price Site t) {r : ℝ}, 0 < r →
      ∀ (a b : Plane) (s : ℝ),
      let L := log (Nat.card R)
      |P.vol r (Gen.concat ∅ (fun i : Bool =>
          if i then (Gen.wire K R b).shift (-s) else Gen.wire K R a))
        - ∫ z : ℝ, (r * dist a b * √L * z - s)⁺ ∂gaussianReal 0 1| ≤
        C * r * (‖a‖ + ‖b‖) * log (2 + L)

end OAI.NumberTheory.HeckeWeil.Prism
