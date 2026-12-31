module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov
public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch

/-!
# Horizontal pads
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

variable [Serre.Available.{0}]

namespace Gov

abbrev Pad (H : Gov g W L) (U : UFrame I) :=
  (H.script.theme I).Pad U

abbrev hub (H : Gov g W L) (D : Depot L) (F : Face) (i : H.Pad U) :=
  D.hub (H.years I) F i

/-- Full-palette pad, regular. -/
abbrev RApt (R : RGov g K L) (c : County g K I) (x : Ramp g.clock I) (i : R.Pad U) :=
  (R.rPatch c x).Apt x.shape x.shape i

/-- Full-palette pad, generic. -/
abbrev GApt (G : GGov g L) (x : Ramp g.clock I) (i : G.Pad U) :=
  (G.gPatch x).Apt x.shape x.shape i

end Gov
end OAI.NumberTheory.Langlands.ArithmeticShtukas
