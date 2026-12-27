module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.FormulaTerms
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Impl.Formula

/-!
# Explicit formula in terms of signed orders (pre-location)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common MeasureTheory Set
open scoped ComplexConjugate Real

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  (r : Irr Gal(K/ℚ)) {H : ℂ → ℂ}

theorem archLogDeriv_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
      (r : Irr Gal(K/ℚ)) (v : ℝ),
      r.d * (Real.log (2+|v|) / 2 - C) ≤ (archLogDeriv r (center v)).re := by
  exact Impl.archLogDeriv_lower

theorem norm_archLogDeriv :
    ∃ C : ℝ, 0 < C ∧ ∀ v, ‖archLogDeriv r (center v)‖ ≤ C * Real.log (2+|v|) := by
  exact Impl.norm_archLogDeriv r

theorem continuous_archLogDeriv : Continuous (fun y => archLogDeriv r (center y)) := by
  exact Impl.continuous_archLogDeriv r

theorem integrable_archLogDeriv (hh : Differentiable ℂ H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2) :
    Integrable (fun y => H (center y) * archLogDeriv r (center y)) := by
  exact Impl.integrable_archLogDeriv r hh hb

variable [Places K]

theorem integrable_primeTerm (hh : Differentiable ℂ H)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2)
    (j : Nat.Primes × ℕ+) :
    Integrable (fun y => H (center y) * primeTerm r j (center y)) := by
  exact Impl.integrable_primeTerm r hh hb j

open scoped Classical in
theorem signedOrder_formula (hh : Differentiable ℂ H)
    (hs : ∀ z, H (1 - conj z) = conj (H z))
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ z, z.re ∈ Icc (-1) 2 → ‖H z‖ ≤ C / (1+|z.im|)^2) :
    HasSum (fun j => (∫ y, H (center y) * primeTerm r j (center y)).re / π)
      ((if r = 1 then (H 0 + H 1).re else 0) +
        (∫ y, H (center y) * archLogDeriv r (center y)).re / π -
        (∑' s, (signedOrder r s : ℂ) * H s).re) := by
  exact Impl.signedOrder_formula r hh hs hb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
