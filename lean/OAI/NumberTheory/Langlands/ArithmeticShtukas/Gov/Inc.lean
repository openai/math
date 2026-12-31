module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-!
Incidence arrow of full-face pad appointments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]

variable [Serre.Available.{0}]
variable {s : Stage g.d.N} {S : Finset Nat.Primes}
variable {R : RGov g K L} {G : GGov g L}

variable {D : Depot L}

namespace Gov
open _root_.CategoryTheory

variable {W : Type}

structure At (H : Gov g W L) (d : District g W I) (n : ℕ)
    (x : Palette g.clock U) (i : H.Pad U) : Prop where
  pal : d.Pal n x
  apt : (H.bureau.patch d x.toRamp).Apt x.shape x.shape i

abbrev inc (H : Gov g W L) (D : Depot L) (d : District g W I)
    (x y : Palette g.clock U) (i j : H.Pad U) :
    (H.hub D x.shape i).C ⟶ (H.hub D y.shape j).C :=
  D.walk (H.years I) (H.bureau.patch d y.toRamp) x.shape y.shape i j ≫
    D.enter U (H.years I) x.shape y.shape j.data

abbrev AbsAt (R : RGov g K L) (p : AbsPlan g K) (n : ℕ)
    (x : Palette g.clock U) (i : R.Pad U) :=
  R.At (County.absolute p).district n x i

abbrev absInc (R : RGov g K L) (D : Depot L) (p : AbsPlan g K)
    (x y : Palette g.clock U) (i j : R.Pad U) :=
  R.inc D (County.absolute p).district x y i j

end Gov

end OAI.NumberTheory.Langlands.ArithmeticShtukas
