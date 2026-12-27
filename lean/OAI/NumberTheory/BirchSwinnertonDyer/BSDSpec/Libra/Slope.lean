module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Libra.Calibration

/-!
# Dyadic slope of a page quotient

Integrality of calibrated quotient arrows and of sections,
after scaling by powers of 2 in opposite directions.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSDSpec.Libra
open Laurent Ports

variable {P : Plaza} {H : Alphabet P} {D : Board H ℝ}

open scoped Classical in
/--
On the interval with **log** cutoffs `lo`, `hi`, dyadic slopes are between
`1 / exp hi` and `1 / exp lo` (log norms per unit of pole width).
For all large enough poles, up to just a common denominator `d`, the
`v` are integral after multiplying by a power of 2; split onto with
integral sections after a corresponding (smaller) scaling.

As in `Presents`, equations on the archimedean realization suffice.
-/
def Slope (lo hi : ℝ) (S : Span D) (U : Grain D) (ι : Type)
    (v : ∀ {n} (_h : S.N ≤ n), ι → QMap (S.hi _h) U) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (h : S.N ≤ n) (k : ℕ) (i : ι),
    (↑n ≤ k * Real.exp lo * Real.log 2 →
      ∃ f : (S.hi h).Map U, Mild f.arch ∧ f.arch = (2^k * d : ℕ) • (v h i).arch) ∧
    (k * Real.exp hi * Real.log 2 ≤ ↑n →
      ∃ s : U.Map (S.hi h), Mild s.arch ∧
        ∀ j, (2^k : ℕ) • (s.arch ≫ (v h j).arch) = if i = j then d • 𝟙 _ else 0)

variable {X : Span D}

/-- Dyadic slope condition on the Tate-square quotient. -/
def Lamp.Sloped (j : Lamp X) (lo hi : ℝ) : Prop :=
  Slope lo hi X j.B Unit (fun h _ => j.q h)

/-- Dyadic slope condition on the Lie quotient. -/
def Lyra.Sloped {j : Lamp X} {Y : Span D} {ι : Type} (l : Lyra j Y ι) (lo hi : ℝ) : Prop :=
  Slope lo hi Y j.L ι l.π

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
