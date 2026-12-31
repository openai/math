module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Buoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.HEligible

/-!
# Pixel: propagation among floating buoys

P9 TP.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pixel



open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
structure FleetlineAPI : Prop where
  wide {I : ℕ → Type} (w : HB I) :
    ∃ x : Buoy I K, x.Floats ∧ x.Flat ∧ w ≤ HP.width x.pole
  upper {I : ℕ → Type} {x y : Buoy I K} :
    x.Floats → y.Floats →
    ∃ z : Buoy I K, z.Floats ∧ z.Flat ∧ x.pole ≤ z.pole ∧ y.pole ≤ z.pole
  propagate {I : ℕ → Type} {x : Buoy I K} {E : HS I K} :
    x.Floats → 0 ≤ E → E.Short →
    ∃ y : Buoy I K, y.Floats ∧ y.Flat ∧
      ∀ {z : Buoy I K} {i j}, y.pole ≤ z.pole → i ≠ j →
        HEligible (seam i j E) (mark i x.pole) (mark j z.pole)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pixel

