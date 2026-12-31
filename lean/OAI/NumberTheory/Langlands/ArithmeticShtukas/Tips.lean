module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spark

/-!
# Generic gratuity

Fixed donor; fixed measured slot of a suitable chamber spark.
Here packaging the reading at full palette pads. Intended to be
realized by straight billing.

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

structure Tips (D : Depot L) (G : GGov g L) where
  read {I : Type} {U : UFrame I} (c : I → Multiplier) (p : Spark g) (i : G.Pad U) :
    (G.hub D p.face i).C.Obj → ℂ

variable {D : Depot L}

def Tips.Same (a b : Tips D G) : Prop :=
  ∀ {I : Type} {U : UFrame I} (c : I → Multiplier) {p : Spark g} {i : G.Pad U},
    p.Short → G.GApt (p.ramp I) i → a.read c p i = b.read c p i

end OAI.NumberTheory.Langlands.ArithmeticShtukas
