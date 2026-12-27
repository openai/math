module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Transport

/-!
## Axial version of transport

For the extension theorem, as regards its invariance hypothesis we
can restrict to testing permutations purely of distinguished axes.
Moreover any subgroup in the reference rectangle (finite coefficients)
has countable support for this action. Laws here, access in WorldAxial.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Realization

variable (R : Realization)

/-- The permutation fixes all blocks of all colors other than the
distinguished one (dedicated single-axis color). -/
def Axial (g : R.Γ) : Prop := ∀ ω, g (some ω) = 1

/-- Invariance under axial permutations fixing T pointwise. -/
def AxiallyOver (T : Set ℝ) {M : Type} [AddCommGroup M]
    (H : Subobject (R.q.up.W M)) : Prop :=
  ∀ g : R.Γ, R.Axial g → (∀ i ∈ T, g none i = i) → ((R.upAction M).act g).sub H = H

structure AxialLaws : Prop where
  countable {M : Type} [AddCommGroup M] [Finite M]
      (H : Subobject (R.q.up.W M))
      (hle : H ≤ (R.rect Box.base).up.group R.q.up M) :
    ∃ T : Set ℝ, T.Countable ∧ R.AxiallyOver T H
  extend {T : Set ℝ} (hT : T.Countable) {M : Type} [AddCommGroup M] [Finite M]
      (H : Subobject (R.q.up.W M))
      (hle : H ≤ (R.rect Box.base).up.group R.q.up M)
      (hinv : R.AxiallyOver T H) :
    ∃ E, R.Extension T H E

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
