module

public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
public import OAI.Probability.Langlands.ProbabilityDefs

/-!
# Compression contract at fixed width (generic)

Paper 7; same engine as the paper 1 restriction. This API abstracts exactly the
generic comparison rules needed to build packets using the output of the search.
Both sides use total units on the same scale.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Probability.Langlands

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]

/-- Comparison rules for the compressed signal and class of recognized tests. -/
structure Compress (D : Degree L) (E : Degree M) where
  S : Score L → Score M
  Rec : Score L → Prop
  mass : rk (⊤ : M) = rk (⊤ : L)
  inRange {f a b} : Score.InRange f a b → (S f).InRange a b
  constant (a) : S (.constant a) = .constant a
  addConst {f} : Score.Bounded f → ∀ a, S (f.addConst a) = (S f).addConst a
  scale {f} : Score.Bounded f → ∀ a, S (f.scale a) = (S f).scale a
  add_le {f g} : Score.Bounded f → Score.Bounded g → S f + S g ≤ S (f + g)
  call {f} : Score.Bounded f → ∀ a, callPayoff (S f).law a ≤ callPayoff f.law a
  mono {f g} : Score.Bounded f → Score.Bounded g → (∀ a, ∃ v, IsCompl (f.ge a) v) →
    f ≤ g → S f ≤ S g
  rec_of_law {f} : Score.Bounded f → (∀ a, ∃ v, IsCompl (f.ge a) v) →
    (S f).law = f.law → Rec f
  rec_bounded {f} : Rec f → f.Bounded
  rec_constant (a) : Rec (.constant a)
  rec_addConst {f} : Rec f → ∀ a, Rec (f.addConst a)
  rec_scale {f} : Rec f → ∀ a, Rec (f.scale a)
  rec_sup {f g} : Rec f → Rec g → Rec (f ⊔ g)
  mono_rec {f g} : Rec f → Score.Bounded g → f ≤ g → S f ≤ S g
  law {f} : Rec f → (S f).law = f.law
  pairLaw {f g} : Rec f → Rec g → (S f).pairLaw (S g) = f.pairLaw g
  sup {f g} : Rec f → Rec g → S (f ⊔ g) = S f ⊔ S g
  add {f g} : Rec f → Rec g → S (f + g) = S f + S g
  neutral {f} : Score.Bounded f → (∀ a, D (f.ge a) = 0) → ∀ a, E ((S f).ge a) = 0
  trial {f} : Score.Bounded f → ∀ t : ℝ, ∃ U : M,
    ↑(t * rk U + (S f).mean - (S f).pair (.ind U)) - E U ≤
      ↑((S (D + f.degree).hn ⊓ .constant t).mean)

end OAI.NumberTheory.Langlands
