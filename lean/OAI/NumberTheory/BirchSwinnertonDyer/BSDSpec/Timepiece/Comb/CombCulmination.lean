module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Ratchet


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open CategoryTheory Limits

universe v u

def Conclusions (p : Nat.Primes) (E : Enamel p) : Prop :=
  ∀ (C : Type u) [Category.{v} C] [Abelian C] (l : C → ℝ), GoodLength l →
    ∀ X : C, ¬IsZero X → ((p : ℕ) : End X) = 0 →
      ∃ _ : Calculus (End X), ∀ G : Grid (End X), Verdict l p G ∧ Ratchet E l G

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
