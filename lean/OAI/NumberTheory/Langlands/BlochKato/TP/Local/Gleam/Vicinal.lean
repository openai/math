module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Fit
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Gleam

/-!
# Gleam hypothesis in the vicinity of the diagonal

Regularity, cofinality, quantitative joint support and Kummer
compatibility on slots and caps over seams.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R : Type} [Ring R]
  {p : ℕ} [Fact p.Prime] {W : Warp R (Paint K)}


namespace Gleam

variable (g : Gleam p W (tack K))

abbrev venue (x y : ℕ) (e : Seam K) : Venue p W :=
  ⟨x, y, e, fun n => g.lit n x, fun n => g.lit n y⟩

structure Vicinal : Prop where
  pair {x y : ℕ} {e : Seam K} :
    x ≠ y → 0 ≤ e → HasCompactSupport e → (g.venue x y e).PairGood
  fit {x y : ℕ} {e : Seam K} {l h b : ℝ} :
    x ≠ y → e.Sash l h b → 0 < b → (g.venue x y e).Fit l h b

end Gleam

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
