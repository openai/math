module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PackPool

/-!
# Disjoint pairs of pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack

/-- Ordered pair of disjoint pools. -/
structure Duo (C : Context) where
  P : Pool C
  Q : Pool C
  apart : Disjoint P.supp Q.supp

abbrev Duo.supp {C} (d : Duo C) := d.P.supp ∪ d.Q.supp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TwoPack
