module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Spell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Act

/-! Act accessor. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet

variable {C : P4.Context} (D : Sheet C) {n : Node} (a : Wheel C n) {M N : FAb}

lemma act_eq (f : Paint → (M ⟶ N)) :
    D.act a f = D.words a f := by
  rfl

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
