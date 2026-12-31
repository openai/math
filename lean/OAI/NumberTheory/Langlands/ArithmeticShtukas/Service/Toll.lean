module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.FlightFactor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs

/-!
Read a fixed visit on the campaign palette.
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

variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

abbrev landing (v : LongVisit g K I) (x : Ramp g.clock I) (i) :=
  g.plainLag Q.scope (v.k i) ((v.foldRamp x).colors i)

/-- `A` is the visible face; may be smaller than the palette. -/
abbrev toll (r : Q.RHitch R) (a : Q.film.Tariff D) (c : I → Multiplier)
    (A : Face) (x : Ramp g.clock I) (v : LongVisit g K I) (i : R.Pad U) :
    (R.hub D A i).C.Obj → ℂ :=
  Q.rClaim r a c A x.shape (Q.landing v x) i

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
