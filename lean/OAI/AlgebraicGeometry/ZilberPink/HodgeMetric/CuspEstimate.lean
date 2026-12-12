module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CuspBound
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.GaugeSize
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LocalBound

/-!
# The cuspEstimate estimate
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open FlagGeneration.GrowthBounds
open Groups (FI)
variable [Tangent.Current]
variable {n : ℕ → FI} {b : NearbyMark B} {V : ∀ m, PeriodVariation B (n m)}
variable {c : ∀ m, BoundaryVariation b (V m)} {G : VariationBase B}

theorem excellent_estimate (h : UniformPeriod G c) {S : Set B.D.Mark}
    (W : Window S) (a : GrowthTerm) :
    BoundExists fun t => ∀ m, CuspEstimate S (c m) (a.eval m) (t.eval m) := by
  suffices p : Generous fun m K => CuspEstimate S (c m) (a.eval m) K from ⟨_,p.atBill⟩
  start_wallet 5
  intro m K w
  have q := h.polarization.pay m
  exact {
    ge := w.lower 2
    light := HeightBound.extend (h.N.pay m) le_rfl (w.get _)
    polar := (q.fst.znorm.zmax q.snd.znorm).zpay w
    gauge_bound := (h.gauge_size W).use w
    neighborhood := (h.on_arc W a).use w }

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
