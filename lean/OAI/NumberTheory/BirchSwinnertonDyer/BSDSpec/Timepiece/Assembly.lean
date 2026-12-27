module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Recovery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.CombCulmination


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

universe v u

def Assembly : Prop :=
  ∀ p : Nat.Primes, ∃ E : Enamel p, E.Cyclotomic ∧
    Reed.Result E.toCaliber ∧
    Recognizes.{v} E ∧
    Comb.Conclusions.{v,u} p E

/-- As a single proposition, at fixed universes. -/
def Theorem : Prop := Assembly.{1,1}

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece
