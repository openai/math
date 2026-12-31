module

public import OAI.NumberTheory.Langlands.ED.Mix.Income
public import OAI.NumberTheory.Langlands.ED.Mix.Patch.Sound

/-!
# Two forecast estimates from point patches to a slot

Here both are written with all prices untwisted (the point patches
use plain translation). Application of `Cost`: if n is the desired
penalty for a rank deficit, adjust it at points to k = n + c * scale
to account for the twist, and at slot to p = n + C.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED.Mix.Forecast

open ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {R : Arith}

def Exact (g : Profile G) (mult price : ℝ) (X : TimeGroup G → Patch R) (Y : Patch R) : Prop :=
  ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
    (∀ z ∈ tsupport g, (X z).Full u (f z)) →
    Y.rank = mult * g.mass * u →
    Y.d ≤ ↑(u * price + mult * income g f)

def Cost (g : Profile G) (mult price : ℝ) (k : TimeGroup G → ℝ) (p : ℝ)
    (X : TimeGroup G → Patch R) (Y : Patch R) : Prop :=
  ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
    (∀ z ∈ tsupport g, (X z).Budget (k z) u (f z)) →
    Y.rank ≤ mult * g.mass * u ∧
      Y.d ≤ ↑(u * price + mult * income g f + p * (mult * g.mass * u - Y.rank))

end OAI.NumberTheory.Langlands.ED.Mix.Forecast
