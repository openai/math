module

public import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Defs

set_option autoImplicit false

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.TPM

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.RankCircuits Filter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Deck E} {J : Type}

def Mobile (C : ℝ) (t : ℕ+) (l r : J → D.S.Site)
    {A : Type} (N : Layout J A) : Prop :=
  ∀ j, Real.log (Nat.card (N.Leg j)) ≤ C ∨
    (l j ∈ Set.range D.a.site ∧ r j ∈ Set.range D.a.site ∧
     Real.log (Nat.card (N.Leg j)) ≤ C * (1 + Real.log t))

class ArchMotion : Prop where
  convex {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] {D : Deck E} {K : Type} [Field K] [NumberField K]
      {B : Board D K} {u : Ultrafilter ℕ+} (hu : u.toFilter ≤ atTop) {σ : Arch K}
      (s : Sample B u (.arch σ))
      {J : Type} [Finite J] {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
      {l r m : J → D.S.Site} (hm : ∀ j, Scene.Mix τ (l j) (r j) (m j))
      {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
      ∀ᶠ i in s.f.toFilter, ∀ {A : Type} [Finite A] (N : Layout J A),
        Mobile (D := D) C i.1 l r N → ∀ T : A → ℂ,
        i.2.price.real (N.map m) T ≤ (1-τ) * i.2.price.real (N.map l) T +
          τ * i.2.price.real (N.map r) T + ε

end OAI.NumberTheory.BSD.RADCOM.TPM
