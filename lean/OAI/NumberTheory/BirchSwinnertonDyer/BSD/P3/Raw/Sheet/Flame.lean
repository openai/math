module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Seed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Ember
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Seed

/-! Seed accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet

lemma seed_eq {C : P4.Context} (D : Sheet C) (a : Spokes) :
    D.seed a = D.fire a := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet
