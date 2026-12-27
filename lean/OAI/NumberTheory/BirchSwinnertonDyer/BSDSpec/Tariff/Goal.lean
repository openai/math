module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Scene
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Local
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price


set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff

@[expose] public def Goal : Prop :=
  GoodCounts ∧ ∃ F, Scene F ∧ Price F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff
