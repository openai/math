module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Representing cost on visible cuts by event scores. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory

variable {L Ω : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω]

/-- An interval of events. -/
structure Span (E F : Set Ω) : Prop where
  lo : MeasurableSet E
  hi : MeasurableSet F
  le : E ⊆ F

/-- Cells reflecting measure by rank. Does not assert preservation of
binary meet/join, or endpoints. -/
structure Counts (μ : Measure Ω) (cell : Set Ω → L) : Prop where
  order {E F} (h : Span E F) : cell E ≤ cell F
  size {E F} (h : Span E F) : rk (cell F) - rk (cell E) = μ.real (F \ E)

/-- The score represents degree on cells, and bounds calls on all cuts. -/
structure Rated (μ : Measure Ω) (cell : Set Ω → L) (a : L → ℝ)
    (s : Ω → ℝ) : Prop extends Counts μ cell, Tariff a where
  meas : Measurable s
  int : Integrable s μ
  due {E F} (h : Span E F) : a (cell F) - a (cell E) = ∫ x in F \ E, s x ∂μ
  dom {E F} (h : Span E F) (t : ℝ) :
    win a (cell E) (cell F) t ≤ ∫ x in F \ E, max (s x - t) 0 ∂μ

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
