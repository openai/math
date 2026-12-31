module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Badge.Sleeve
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
public import OAI.NumberTheory.Langlands.WireTransverse
public import OAI.NumberTheory.Langlands.WireSys.Compact

/-!
# Stable edges: matching and obstruction
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open NumberTheory.Langlands

open Badge Mosaic _root_.MeasureTheory

/-- Matching yields a stable edge detecting the pin effect. -/
def Badge.Stability : Prop :=
  ∀ {W : Ac.{0}} [Tensor W] {B L : WireSys W}
    [B.Complete] [B.Independent] [L.Complete] [L.Independent],
    Packs B.mass → UniversalTransverse B.mass →
    ∀ (j : B.Emb L) {r : Word → ℝ} {μ : Measure Pattern},
      ArrayLaw r μ → ∀ p : Bolts B, Arrives r p → Sticks j p →
        ∃ q : Button B, Presents r q ∧ Flickers j q.P

/-- The stable edge and cocycle splitting contradict pinned variation.
Requires nontrivial density. -/
def Coda.Obstruction : Prop :=
  ∀ {W : Ac.{0}} [Tensor W] {B L : WireSys W}
    [B.Complete] [B.Independent] [L.Complete] [L.Independent],
    Packs B.mass → B.AllSplit →
    ∀ {r : Word → ℝ} {ρ : ℝ} {μ : Measure Pattern}, 0 < ρ → ρ < 1 →
      Fabric r ρ → ArrayLaw r μ → ∀ (j : B.Emb L) (p : Button B),
        Presents r p → Flickers j p.P → False

end OAI.ArithmeticGeometry.Langlands.Viaduct
