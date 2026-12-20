module

public import OAI.NumberTheory.BSD.C02.Compare.Path

public section
namespace OAI.NumberTheory.BSD.C02

open NumberField

class ColumnAPI : Prop where
  realized {B : Bench} (R : Run B) {A : Row Time}
      (b : (t : Time) → Comb (𝓞 B.F) (A t))
      (h : ∃ M, ∀ t i, |(b t).score i| ≤ M) :
    Duo.Realized R (.columns B b)

end OAI.NumberTheory.BSD.C02
