module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad

/-!
# Full-palette points of a district
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
  {I : Type} {U : UFrame I}
  {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {W : Type}

namespace Gov
open _root_.CategoryTheory Travel
variable (H : Gov g W L)

/-- A unary palette at a slot; a full pad there. -/
structure Spot (A : District g W I) (slot : ℕ) (x : Palette g.clock U)
    (i : H.Pad U) : Prop where
  pal : A.Pal slot x
  apt : (H.bureau.patch A x.toRamp).Apt x.shape x.shape i

/-- The motion toward a larger spot, first keeping visibility, then entering. -/
def up (D : Depot L) (A : District g W I) (x : Palette g.clock U) (i : H.Pad U)
    (y : Palette g.clock U) (j : H.Pad U) :
    (H.hub D x.shape i).C ⟶ (H.hub D y.shape j).C :=
  D.walk (H.years I) (H.bureau.patch A y.toRamp) x.shape y.shape i j ≫
    (D.fleet U (H.years I)).tram.enter x.shape y.shape j.data

abbrev ASpot (R : RGov g K L) (p : AbsPlan g K) (slot : ℕ) (x : Palette g.clock U)
    (i : R.Pad U) :=
  R.Spot (County.absolute p).district slot x i

abbrev aUp (R : RGov g K L) (D : Depot L) (p : AbsPlan g K) (x : Palette g.clock U)
    (i : R.Pad U) (y : Palette g.clock U) (j : R.Pad U) :=
  R.up D (County.absolute p).district x i y j

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
