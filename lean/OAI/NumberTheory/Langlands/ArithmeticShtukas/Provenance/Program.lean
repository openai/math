module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Premiere.Premiere
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Billed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Playback

/-!
# Itinerary criterion, over parameters

And prefix for comparison from another D⁺ presentation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open _root_.Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable [Serre.Available.{0}] {w : Street g K L}

open DG SatakeEq


variable (p : Premiere w) (x : Estate w)

/- Fixed parameters of the itinerary: -/

-- The rank venue.
abbrev rankVenue := w.G p.S (loose g)
-- Year movements there.
abbrev engine := motors (w.traffic p.S (loose g))
-- Actual venue.
abbrev venue := w.Q p.d p.good
-- Year movement into the actual venue.
abbrev exposure :=
  exposes p.d (venue p) (w.h p.S (loose g) p.d p.good) p.c
-- Tariffs at actual stationary endings.
abbrev fee :=
  pays p.d (venue p) (x.a p.d p.good) p.m.p p.c

abbrev Pad := (rankVenue p).Pad mainU
abbrev anchorD (j : Pad p) := dplus (rankVenue p) w.D p.m.p j
abbrev boardingD (i : Pad p) :=
  (salon (rankVenue p) w.D (fullSpark p.m.p) i).C

/-- One itinerary at these parameters. -/
structure Program where
  j : Pad p
  i : Pad p
  board : anchorD p j ⟶ boardingD p i
  move : (Fin g.n → ZF K g.ι) → (anchorD p j ⟶ anchorD p j)
  salary : (boardingD p i).Obj → ℂ
  itinerary : Itinerary (rankVenue p) w.D (venue p) p.m.p p.c j i
    board (engine p) (exposure p) (fee p x) move salary

/-- A comparison to an anchor. -/
structure Preface (B : DGCat.{0}) where
  A : DGCat.{0}
  [stable : Stable A]
  e : A ⟶ B
  [iso : IsIso e]

attribute [instance] Preface.stable Preface.iso

namespace Program

variable {p x} (b : Program p x)

abbrev B := anchorD p b.j
abbrev y (X : b.B.Obj) := b.salary (b.board.h.obj X)
abbrev original := atBase b.move b.y

abbrev played (a : Preface b.B) := prefixed a.e b.move b.y

end Program

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
