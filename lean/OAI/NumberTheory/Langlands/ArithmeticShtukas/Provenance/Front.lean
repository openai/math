module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor

/-!
# Moving even before entering the mixer
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F] {g : Config F} {L : Ac.{0}} [Tensor L]
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable (p : Spark g) (z : Fin g.n → ZF K g.ι)

/-- Moved spark. -/
abbrev translated := p.atTurn (direction g z)

variable [Serre.Available.{0}] {G : GGov g L}

/-- Change of coordinates (singleton or mixer), for use with approved stations. -/
structure Flies (k : Engine G) (X : Face) (i i' : G.Pad mainU) : Prop where
  name : i.name = i'.name
  air : k.Air (G.coupon _) (G.coupon _) g.dimensions X i.data i'.data
    (g.clock.vol (direction g z))

variable {p z}

/-- Another recipe for travel:
move at the singleton, then enter the translated mixer, then return
by the chain through the original mixer (we specify the traveler’s
motion by a commuting square, as in `Travels`). We require the mixer
stations to permit the same change of coordinates. -/
structure Front (G : GGov g L) (D : Depot L) (p : Spark g) (j i : G.Pad mainU)
    (board : dplus G D p j ⟶ (salon G D (fullSpark p) i).C)
    (z : Fin g.n → ZF K g.ι) (k : Engine G)
    (f : dplus G D p j ⟶ dplus G D p j) : Prop where
  enter : OnBoard G D p j i board
  short : p.Short
  equivalence : IsIso f
  path : ∃ j' i' board', OnBoard G D (translated p z) j' i' board' ∧
    Flies z k {p.hub} j j' ∧ Flies z k p.face i i' ∧
    ∃ back, Commuting G D p.slot (shifted p z) (fullSpark p) i' i back ∧
      f ≫ board = D.emit k {p.hub} j.data j'.data ≫ board' ≫ back

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
