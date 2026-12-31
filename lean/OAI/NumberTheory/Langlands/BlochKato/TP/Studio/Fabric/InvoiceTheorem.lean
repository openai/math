module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Invoice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.FramePalette
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Loom

/-!
# Marked Riemann–Roch for concrete frames (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Fabric

/-- Null, positive-width length formula and boosted inertia imply length formula
on marked forests. -/
def InvoiceTheorem : Prop :=
  ∀ ⦃E : Point⦄ ⦃K : Type⦄ [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    ⦃F : Fabric E.R (Paint K)⦄ ⦃P : Packets K⦄ ⦃b : ℕ → ℝ⦄ ⦃a : Roads (Seam K)⦄
    ⦃k : Finset ℕ → ℝ⦄,
  (∀ i, 0 < b i) → F.Loom (P.bed b) a → F.Boost (P.bed b) a →
  (∀ ⦃L⦄, Forest a L → ∀ d, (F.slot L d).EulerFinite) →
  (∀ ⦃d⦄, P.Null d → (∀ i, 0 < (P.bed b).w d i) →
    ∀ ⦃I⦄, d.axes ⊆ I →
      (E.length (F.W d)).toReal = k I * ∏ i ∈ I, (P.bed b).w d i) →
  F.Invoice (P.bed b) a k

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
