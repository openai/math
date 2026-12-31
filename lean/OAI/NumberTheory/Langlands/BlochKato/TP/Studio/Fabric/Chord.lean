module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Tack
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.Place.Period

/-!
# A guard with a near-sharp slope

Use uniform pins on both axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [Ring R]

def Chord (F : Fabric R (Paint K)) :=
  ∀ ⦃i j : ℕ⦄, i ≠ j → ∀ ⦃p : Seam K⦄, 0 ≤ p →
  ∀ ⦃lo L H : ℝ⦄, 0 ≤ L → (∀ z, 0 < p z → z.1.toAdd ∈ Set.Icc lo (lo+L)) →
    (∀ z, p z ≤ H) →
    ∀ (v : Place ℚ) ⦃η x y : ℝ⦄, 0 < η → η < 1 → 0 ≤ y →
      (L + 3 * (v.period + 1)) / η^2 * H ≤ x →
      Real.exp (-lo) * y / (1-η)^2 ≤ x →
      F.Guard {seam i j p, tack K j (y • Pin.base v)} (tack K i (x • Pin.base v))

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
