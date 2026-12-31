module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Energy of a raw degree

`p` is the domain predicate. `d` only matters on it.
`fuel p d` is **unhalved** slope energy via the profit integral,
not requiring upper semicontinuity. For P2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (p : L → Prop) (d : L → ℝ)

structure IsRaw : Prop where
  bot : p ⊥
  top : p ⊤
  zero : d ⊥ = 0
  bounded : ∃ C, ∀ x, p x → d x ≤ C

structure GoodRaw : Prop extends IsRaw p d where
  sup : ∀ {x y}, p x → p y → p (x ⊔ y)
  inf : ∀ {x y}, p x → p y → p (x ⊓ y)
  supermod : ∀ {x y}, p x → p y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)

variable [Ranked L]

def rawProfit (t : ℝ) : ℝ := ⨆ x : Subtype p, d x - t * rk (x : L)

def rawPut (t : ℝ) : ℝ := rawProfit p d t - (d ⊤ - t * rk (⊤ : L))

def fuelKernel (t : ℝ) : ℝ :=
  rawProfit p d t - if t ≤ 0 then d ⊤ - t * rk (⊤ : L) else 0

def fuel : ℝ≥0∞ :=
  2 * ∫⁻ t, ENNReal.ofReal (fuelKernel p d t)

end OAI.NumberTheory.Langlands
