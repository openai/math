module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HyperRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Palette

/-!
# Envelope prerequisites on hyper twists
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal


namespace Envelope

/-- Geometry prerequisites on hyper batches. -/
class Silver : Prop where
  total
      {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K]
      {I : ℕ → Type} (P : Packets K) (b : ℕ → ℝ) :
    (∀ i, 0 < b i) → QBatch I → ∀ d : HD I K, Scale.QP' ((P.space b).total (reps d))
  uniform
      {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K]
      {I : ℕ → Type} (P : Packets K) (b : ℕ → ℝ) :
    0 ≤ b → QBatch I → ∀ d : HD I K,
      ∃ e ≥ d, 0 ≤ e ∧ (P.hbar I b).High e ∧
        ∀ᶠ n in Scale.uf.f, ∀ i j, reps e n i = reps e n j
  extend
      {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
      [MeasurableSpace K] [BorelSpace K]
      {I : ℕ → Type} (P : Packets K) {x y : HS I K} :
    x.Short → y.Short → x.Apart y →
      ∃ p ∈ P.hnull I, ∃ q ∈ P.hnull I, x ≤ p ∧ y ≤ q ∧ p.Apart q

end Envelope

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
