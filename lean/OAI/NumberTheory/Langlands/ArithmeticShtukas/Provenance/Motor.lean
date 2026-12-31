module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Commute
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Start

/-!
# Itinerary of a motion

Enter the palette used to read the measurement, via the indicated
arrow; perform motion on coefficients there (interpreted through a
lens); return by entries and inverse entries.

We specify the resulting arrow on the singleton category via
a commuting square; note that the entry used is invertible,
given station/arrow validity.

Authority still needed: that the shift used implements
the coefficient motion.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

/-- Hub itself acts as singleton. -/
abbrev hubOnly (p : Spark g) : Parlor g :=
  ⟨{p.ramp _ with shape := {p.hub}}⟩

/-- Spark itself acts as reading palette. -/
abbrev fullSpark (p : Spark g) : Parlor g :=
  p.palette mainU

/-- Apply motion to distinguished legs. -/
def direction (g : Config F) (z : Fin g.n → ZF K g.ι) : g.d.Leg → ℝ :=
  g.highLag (g.start z)

abbrev shifted (p : Spark g) (z : Fin g.n → ZF K g.ι) : Parlor g :=
  fullSpark (p.atTurn (direction g z))

variable [Serre.Available.{0}]

/-- Type of rank-to-rank shift on this frame. -/
abbrev Engine (G : GGov g L) :=
  Shift (G.years _) (.id mainU) (G.years _)

variable (G : GGov g L) (D : Depot L)
variable (p : Spark g) (j i : G.Pad mainU)

/-- Singleton station. -/
abbrev dplus := (salon G D (hubOnly p) j).C

/-- One particular entry into the reading palette. -/
abbrev OnBoard :=
  Enters G D (hubOnly p) (fullSpark p) j i

/-- Motion realized as a polygonal path. Exposes
station licenses, shift rates, exact arrow. -/
structure Travels (board : dplus G D p j ⟶ (salon G D (fullSpark p) i).C)
    (z : Fin g.n → ZF K g.ι) (k : Engine G)
    (f : dplus G D p j ⟶ dplus G D p j) : Prop where
  enter : OnBoard G D p j i board
  short : p.Short
  equivalence : IsIso f
  path :
    ∃ i', OpenPad G (shifted p z) i' ∧ i.name = i'.name ∧
      k.Air (G.coupon _) (G.coupon _) g.dimensions p.face i.data i'.data
        (g.clock.vol (direction g z)) ∧
      ∃ back, Commuting G D p.slot (shifted p z) (fullSpark p) i' i back ∧
        f ≫ board = board ≫ D.emit k p.face i.data i'.data ≫ back

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
