module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Market
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Gallery

/-!
# Cost-chart-level market package
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad Light ED
open Cap hiding Cost
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (χ : Rates K) (A : Chart (Pole K)) (w : Widths)
variable {R : Type} [CommRing R] [Algebra K0 R]
variable (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E]
variable [Quartic] [Package]

/-- Market estimates, concrete mixed defect estimate,
and the resulting gauges. -/
structure Carriage : Prop where
  ok : (B.dye E w).OK
  oil : (B.cadre E w).Oiled (B.ember E w)
  face : (B.dye E w).Face χ
  market (M : ℕ) [NeZero M] : Market A w B E M (·.Sound E)
  vertical (M : ℕ) [NeZero M] {x y : ℕ} :
    x ≠ y →
    ∀ (v : Place ℚ) {h : ℝ}, 0 ≤ h →
      ∀ {a : Pole K}, Pole.pin K (Pin.base v) ⊓ a = 0 → A.width a = 1 →
      ∀ {F τ}, χ.Rated F τ →
      SeamWard A w B E M x y (coin K v h) a F.moment (χ.catalog.seamShape B x y F)

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
