module

public import OAI.NumberTheory.BSD.AG.Metric.UnaryDefs
public import OAI.NumberTheory.ShaFiniteness.Section.Operations

/-!
## Norm of a leading coefficient

Estimate at the origin via the global canonical sup norm. At finite
places the bound is lossless (even at bad reduction).

This is framed as evaluation of the residual section after removing
a standard section factor, so in particular no choice of a
neighborhood frame is needed here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG

open RankCircuits RankCircuits.EC ShaFiniteness

class LeadBound : Prop where
  bound (E : Geo) : ∃ C : ℝ, 0 < C ∧ ∀ (j n : ℕ) (w : World) {f : Pt → ℂ},
    f ∈ Sects E 1 n →
    w.v (f 0) ≤
      w.loss (Real.exp (C * j * Real.log (Real.exp 1 * (j + (n : ℝ)) / j))) *
        supS E (j+n) w (sigmaS^j * f)

end OAI.NumberTheory.BSD.AG
