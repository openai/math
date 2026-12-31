module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Op

/-!
Separating wall cuts in time.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

open Filter Scale

variable {I : ℕ → Type} {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {Λ : Type} [Ring Λ]

def Snip (F : Fabric Λ (HD I K)) (S : Finset (Place ℚ)) : Prop :=
  ∀ x y E r (e : Envoy S x y E r) (a b : ℝ), a < b →
  ∃ u : F.Op F {seam x y E} r,
    ∀ P, 0 ≤ P → P ≤ E → ∀ h : F.Covers {seam x y E} {seam x y P},
      ((∀ᶠ n in uf.f, ∀ i z, 0 < reps P n i z → z.1.toAdd ≤ a) →
        u.restrict h = (1 : F.Op F _ 0).pay e.fee_nonneg) ∧
      ((∀ᶠ n in uf.f, ∀ i z, 0 < reps P n i z → b ≤ z.1.toAdd) →
        u.restrict h = 0)

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
