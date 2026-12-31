module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Room
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Aperture

/-!
# Frame dock at the room records

Literal syntax at every layout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

abbrev Room.dock (a : Room K r) (F : Face) (L : Layout S) : Dock a.bow F L :=
  ⟨(a.years L).screen a.U F a.recd, .direct⟩

namespace Link

variable {a o : Room K r} (e : Link a o)

abbrev projector (F : Face) (L : Layout S) :
    Projector (a.bow.lot F L) (o.bow.lot F L) e.b :=
  ⟨e.scope⟩

/-- The canonical bare emission. -/
abbrev send (F : Face) (L : Layout S) :
    (a.dock F L).D ⟶ (o.dock F L).D :=
  (e.projector F L).emit .direct (a.dock F L).screen (o.dock F L).screen

/-- Use standard representative across all comparisons. -/
abbrev pass (F : Face) (L : Layout S) := (e.send F L).rep

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
