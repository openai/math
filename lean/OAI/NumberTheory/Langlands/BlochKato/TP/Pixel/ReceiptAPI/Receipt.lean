module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Eligible
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamProfile

/-!
# Pixel: base eligible receipts

P9 TP.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio
open scoped NNReal

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure ReceiptAPI : Prop where
  split {p q : Seam K} {a b : ℝ≥0} {t : Pin} {i j} (ij : i ≠ j)
      (p₀ : 0 ≤ p) (pb : ∃ T, p.InBox T) (q₀ : 0 ≤ q) (qb : ∃ T, q.InBox T) :
    0 ≤ t → (∀ z, p z = 0 ∨ q z = 0) →
    0 < a → 0 < b → a + b = 1 →
    Shield (a⁻¹ • p.profile p₀ pb) (b⁻¹ • q.profile q₀ qb) t →
    Eligible (seam i j p) (seam i j q) (mark j (Pole.pin K t))
  spray {p : Seam K} {a b : ℝ≥0} {X Y : Pin} {i j} (ij : i ≠ j)
      (p₀ : 0 ≤ p) (pb : ∃ T, p.InBox T) :
    0 ≤ Y → 0 ≤ X → 0 < a → 0 < b → a + b = 1 →
    ConeSpray (a⁻¹ • p.profile p₀ pb) (b⁻¹ • Y) X →
    Eligible (seam i j p) (mark j (Pole.pin K Y)) (mark i (Pole.pin K X))
  sparse {p q : Seam K} {i j} :
    i ≠ j → 0 ≤ p → (∃ T, p.InBox T) → 0 ≤ q → (∃ T, q.InBox T) →
    (∀ z, p z = 0 ∨ q z = 0) →
    ∃ t : Pin, 0 ≤ t ∧ Eligible (seam i j p) (seam i j q) (mark j (Pole.pin K t))

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

