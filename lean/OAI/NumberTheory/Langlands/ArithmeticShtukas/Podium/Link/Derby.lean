module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Derby

/-!
# Derby of the panel link
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r}

abbrev Link.derby (e : Link a o) (F : Face) (L : Layout S) :
    Laureate.Derby a.bow o.bow F L :=
  ⟨a.dock F L, o.dock F L, e.pass F L⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
