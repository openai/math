module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
public import Mathlib.Algebra.Order.Hom.Monoid

/-! Map of ordinary poles to a more general positive cone (minimal class). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

class HasOrdinary (P : Type*) [AddCommGroup P] [PartialOrder P] where
  ordinary : Pole →+o P

def ordinary (P : Type*) [AddCommGroup P] [PartialOrder P] [HasOrdinary P] :
    Pole →+o P := HasOrdinary.ordinary

instance : HasOrdinary Pole where
  ordinary := .id Pole

@[simp] lemma ordinary_pole (p : Pole) : ordinary Pole p = p := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
