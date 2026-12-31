module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Score

/-!
# Consequences of the classical bootstrap

In particular a long terminal interval of small fields, as in ADS `ydegree.9`
(allowing a smaller fraction of the reversal duration). This conclusion
will only be needed in the full-duration case.

The other predicates here are used to split the strict improvement of the bootstrap.
Compare ADS. The input to spatial recovery is the sharper **temporal**
bound. We are using the global classical bootstrap as well at that point, and
aiming for an improvement of it by just a constant factor.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Years MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

variable [Request] [Design]

section Internal
variable [Moment] [Horizon]

/-- The classical field is smooth up to all edges of the history. -/
def Regular (v : ESU → Action.State) : Prop :=
  ∀ p ∈ iSlab history, CmAt ESU ∞ v p

variable [Tempo]

/-- Sharper temporal bounds on the main part of the history. -/
def Sharper (v : ESU → Action.State) : Prop :=
  ∀ t ∈ centers (-L) (tT - 0.15 * L), ∀ j ≤ D,
    lpNorm (Ederivs (List.replicate j 0) v) 2 (iSlabVol (box t)) ≤ mu t * P t ^ (j + 40)

/-- Improves the Sobolev part of the bootstrap test. -/
def Cheaper (v : ESU → Action.State) : Prop :=
  ∀ t ∈ times, dNorm D (iSlabVol (box t)) v ≤ 1/2 * priceD t

/-- Improves the pointwise part of the bootstrap test. -/
def Smaller (v : ESU → Action.State) : Prop :=
  ∀ p ∈ iSlab history, ‖(v p).vals.a‖ + ‖v p‖/P p.1 ≤ 1/2 * N^(-kap)

/-- Bounds from the score test. -/
structure Paid (v : ESU → Action.State) : Prop where
  regular : Regular v
  score_le : score v ≤ 1
  sob : ∀ t ∈ times, dNorm D (iSlabVol (box t)) v ≤ priceD t
  point : ∀ p ∈ iSlab history, ‖(v p).vals.a‖ + ‖v p‖/P p.1 ≤ N^(-kap)
  jets : ∀ p ∈ iSlab history, ∀ w : List (Fin 4), w.length ≤ D - 8 →
    ‖Ederivs w v p‖ ≤ mu p.1 * P p.1 ^ (D + 101)
  late : ∀ p ∈ iSlab history, tT - 10 * L ≤ p.1 →
    ∀ w : List (Fin 4), w.length ≤ D - 8 → ‖Ederivs w v p‖ ≤ m ^ (0.03 : ℝ)
  terminal : tT = fullT →
    ∀ p ∈ iSlab (Set.Icc ((1 - gam/10)*fullT) (fullT + 2*L)), ∀ w : List (Fin 4),
    w.length ≤ Request.k + 100 → ‖Ederivs w v p‖ ≤ m ^ (0.03 : ℝ)

end Internal

class Bounds [Scene] [Pace] : Prop where
  valid : Ev (∀ [Horizon], TimeOK → ∀ {v}, Regular v → score v ≤ 1 → Paid v)
  improve : Ev (∀ [Horizon], TimeOK → ∀ {v}, Regular v → Cheaper v → Smaller v → score v ≤ 1/2)

section Hyper
variable [Scene] [Pace] [Bounds] [Span] [GoodSpan] {v : Hy (ESU → Action.State)}

lemma paid (hr : Ev (Regular v)) (hb : Ev (score v ≤ 1)) : Ev (Paid v) := by
  filter_upwards [Bounds.valid, GoodSpan.timeOK, hr, hb] with i h t r b
  exact h t r b

lemma improved (hr : Ev (Regular v)) (hc : Ev (Cheaper v)) (hs : Ev (Smaller v)) :
    Ev (score v ≤ 1/2) := by
  filter_upwards [Bounds.improve, GoodSpan.timeOK, hr, hc, hs] with i h t r c s
  exact h t r c s

end Hyper

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
