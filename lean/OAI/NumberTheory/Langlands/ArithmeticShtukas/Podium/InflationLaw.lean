module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Dock
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Breeze
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch

/-!
# Rerole consequence for a room

The boost for adding R₂, under ordinary eligibility and boost
tightness, is invertible as an arrow in DG.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}

namespace Room

variable (a : Room K r) (F : Face)

abbrev inflate :=
  (Winch.boost (inflator r)).send (a.dock F (small r)) (a.dock F (big r))

abbrev Inflating :=
  (Winch.boost (inflator r)).Tight (a.dock F (small r)) (a.dock F (big r))

end Room

class InflationLaw : Prop where
  iso {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
    [Db.Law] [S.Pulls] {a : Room K r} [a.U.CI] {s F} :
    a.Good s F → a.Inflating F → IsIso (DMap.mk (a.inflate F))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
