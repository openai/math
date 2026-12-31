module

public import OAI.LieTheory.Langlands.SmoothDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A finite-order factorization identity

A weak substitute for Dixmier–Malliavin: kernels only of arbitrarily high
finite regularity. Interface.
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology

namespace OAI.LieTheory.Langlands

open NumberTheory.Langlands

universe u

class FiniteDM : Prop where
  /-- Expansion of the Dirac distribution in derivatives of compact kernels. -/
  expand {G : Type u} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (m : ℕ) {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ (r : ℕ) (k : Fin r → G → ℂ) (xs : Fin r → List (LieAlg G)),
      (∀ i, IsC m (k i) ∧ HasCompactSupport (k i) ∧ tsupport (k i) ⊆ s) ∧
      ∀ f : G → ℂ, Smooth f →
        f 1 = ∑ i, ∫ g, k i g * leftItr (xs i) f g ∂μ
  /-- Same with right Haar measure (still left-invariant derivatives). -/
  expand_right {G : Type u} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.inv.IsHaarMeasure]
    (m : ℕ) {s : Set G} (hs : s ∈ 𝓝 1) :
    ∃ (r : ℕ) (k : Fin r → G → ℂ) (xs : Fin r → List (LieAlg G)),
      (∀ i, IsC m (k i) ∧ HasCompactSupport (k i) ∧ tsupport (k i) ⊆ s) ∧
      ∀ f : G → ℂ, Smooth f →
        f 1 = ∑ i, ∫ g, k i g * leftItr (xs i) f g ∂μ

end OAI.LieTheory.Langlands
