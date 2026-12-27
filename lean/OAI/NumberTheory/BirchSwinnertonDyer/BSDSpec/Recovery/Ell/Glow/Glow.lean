module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Kernel.Mask
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.API
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Ell.Positive.Positive

/-!
Positive masked test in one logarithmic window (elliptic discrepancy input).

Transfers a Hermitian prime-power moment across the explicit formula. In
particular the common archimedean contribution is bounded *below* and the
complexity cost (test norm) has no `log Y` term.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Complex
open scoped Real Topology

namespace BSDSpec.Recovery.Ell
open Kernel

namespace Glow
open Filter

theorem test [Contour.Reporter] :
    ∀ᶠ (B : ℝ) in atTop, ∃ Φ : ℝ → ℂ,
      (∀ s, ‖Φ s‖ ≤ Real.sinc (B*s/1000) ^ 24) ∧
      (∀ s, |s| ≤ 1 / √B → Real.sinc (B*s/1000)^24 / 2 ≤ ‖Φ s‖) ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Y L : ℝ) (u : ι → ℝ),
        (∀ i, u i ∈ Set.Icc 0 L) → 1 ≤ L → Real.exp L ≤ B →
        (Fintype.card ι : ℝ) ≤ 2*B*L → ∀ W : ℕ, Real.exp (L+1) ≤ W →
        let d : ℝ := Fintype.card ι
        ∃ col : ℝ → ι → ℂ, ∀ P : Mask ι, ∃ base : ℝ, ∃ φ : ℝ → ℝ,
          -100*d ≤ base ∧ (∀ τ, 0 ≤ φ τ) ∧
          Test (window Y (radius Y B)) (d*(10^11*L/B)) φ ∧
          (∀ τ, P.kills (col τ) → φ τ = 0) ∧
          ∀ (T : Target) (N : ℕ), Curve T N →
            let A : Mat ι := Matrix.of fun i j => ∑ n ∈ Finset.Icc 1 W,
              T.flux n * exp (-I*Y*Real.log n) * Φ (Real.log n - (u i - u j))
            Summable (fun τ : ℝ => T.m (I*τ) * φ τ) ∧
              |(∑' τ : ℝ, T.m (I*τ) * φ τ) - (base + 2 * (P.peek A).re)| ≤
                d * (10^41 + 2*Real.log N) := by
  exact Positive.test

end Glow
end BSDSpec.Recovery.Ell

end OAI.NumberTheory.BirchSwinnertonDyer
