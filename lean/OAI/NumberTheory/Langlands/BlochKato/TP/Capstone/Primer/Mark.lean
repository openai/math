module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre

/-!
# Edge ideals on a rectangular coefficient system

These use pointwise sum tests throughout; on a seam it's precisely the Grip criterion.
This is a changed setting for e.g. *Central zeros* PC1, PC4, RAD5.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer

open Studio

variable {K : Type} [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A single anchor-depth test. Pointwise, y converted to x units at lag z w⁻¹. -/
def Fits (f : TimeGroup K → ℝ) (x y : Pole K) : Prop :=
  ∃ a b : Anchor K, 0 ≤ a ∧ 0 ≤ b ∧ x = Pole.anchor a ∧ y = Pole.anchor b ∧
    ∀ z w : TimeGroup K, 0 < a z → 0 < b w →
      a z + Real.exp (-(z * w⁻¹).1.toAdd) * b w ≤ f (z * w⁻¹)

/-- Ideal of a lag-depth prescription inside one rectangle. -/
def cut (D : Cadre K) (U : Coef) (i j : ℕ) (f : TimeGroup K → ℝ) (d : ℕ →₀ Pole K) :
    Submodule D.E.R (D.M U) :=
  D.X U d ⊓ ⨅ x, ⨅ y, ⨅ (_ : Fits f x y),
    (D.X U (d - Finsupp.single i x) ⊔ D.X U (d - Finsupp.single j y))

/-- Unbounded ideal (sum over rectangles). -/
def ideal (D : Cadre K) (U : Coef) (i j : ℕ) (f : TimeGroup K → ℝ) :
    Submodule D.E.R (D.M U) :=
  ⨆ d, cut D U i j f d

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Primer
