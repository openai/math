module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Geo
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# AV Peel: digit coding contract via the radar comb

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped Gait.Echo.Low

open scoped NNReal
open Studio Light Gait Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} (r : Echo.Radar K J)

/-- Geometric input for peeling on every output row. -/
structure Tickets (n h L : ℕ) (μ : ℝ) (e : Seam K) : Prop where
  reads : r.Reads n e (r.comb n e)
  cover : μ < 1 → Covered (r.comb n e).P (ink K h) (ink K 1)
  pattern (i) : Pattern (r.comb n e) (r.sample n e i) n h L μ

/-- Bit-coding ability at chosen y-width, uniformly at all fixed depths.
Seam can depend on depth; penalty L cannot. Sash condition is `Postcard e`. -/
def Bits (μ : ℝ) : Prop :=
  ∃ L : ℕ, 2 ≤ L ∧
    ∀ h : ℕ, 1 ≤ h → ∃ e : Seam K,
      (∃ c t, e.Sash (c-0.06) (c+0.06) t) ∧
      ∀ᶠ n in atTop, r.Reads n e (r.comb n e) → Tickets r n h L μ e

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel
