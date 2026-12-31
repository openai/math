module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Matinee

/-!
# Ride across palettes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {W : Type} {L : Ac.{0}} [Tensor L]

variable {H : Gov g W L} {q : Fuel} {d e : District g W I}
variable {x y z : Palette g.clock U} {n : ℕ} {A : Face} {i j : H.Pad U}

variable [Serre.Available.{0}] {D : Depot L}

namespace Gov

open _root_.CategoryTheory

abbrev Stop (H : Gov g W L) (U : UFrame I) :=
  Travel.Stop U (Palette g.clock U) (H.script.theme I).Records

abbrev platform (H : Gov g W L) (x : Palette g.clock U) (i : H.Pad U) :
    H.Stop U :=
  ⟨x, i.tempo, i.name, i.data⟩

abbrev through (H : Gov g W L) (D : Depot L) (d : District g W I) (n : ℕ)
    (x y : Palette g.clock U) (i j : H.Pad U) :
    (H.hub D x.shape i).C ⟶ (H.hub D y.shape j).C :=
  (H.bureau.farm U d n).ride (D.fleet U (H.years I)).tram
    (H.platform x i) (H.platform y j)

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
