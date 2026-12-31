module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamTools
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-! # Star calculation hypotheses -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch

open DC Function Studio

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

variable {E : Point}

/-- The ambient star-calculation hypotheses. Here `b` is the vector of
always positive background widths, `ν` the normalization for length
(e.g. log size at finite coefficients). -/
structure Wheel (F : Fabric E.R (Paint K)) (P : Packets K) (b : ℕ → ℝ) (ν : ℝ) : Prop where
  nonneg : 0 ≤ ν
  pos (i) : 0 < b i
  loom : F.Loom (P.bed b) (shortRoad K)
  bounds : F.Bounds (P.bed b) (shortRoad K)
  boost : F.Boost (P.bed b) (shortRoad K)
  finite {l : Route (Pole K) (Seam K)} : l.Legal (shortRoad K) →
    ∀ d, (F.slot l.cuts d).EulerFinite
  invoice : F.Invoice (P.bed b) (shortRoad K) (fun I => ν / ∏ i ∈ I, b i)
  strum (L : ℝ) : 1 ≤ L → ∃ C : ℝ, 0 ≤ C ∧
    ∀ i j : ℕ, i ≠ j → ∀ p : Seam K, 0 ≤ p → p.InBox L →
      ∀ H : ℝ, 0 ≤ H → (∀ z, p z ≤ H) →
        ∀ x : ℝ, 0 ≤ x →
          F.Debit (P.bed b) (seam i j p)
            (Finsupp.single i (-x) + Finsupp.single j (C * (H + x)))

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Clutch
