module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Ride
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Draw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.TicketPad
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff

/-!
A metered claim. Issue through mission, with width drawn at the end.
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

variable {g' : FieldSetup F} (Q : Service g' L P)

variable {y : ℕ → g'.QuakeShape}

abbrev rMeter (r : Q.RHitch R) (U : UFrame I) (c : I → Multiplier) :=
  Q.rEnd r (Draw.after U) (Draw.width c)

abbrev gMeter (h : Q.GHitch K G s) (b : U.Branch V)
    (m : J → s.Packet → TimeGroup K) (c : J → Multiplier) :=
  Q.gEnd h (b.trans (Draw.after V)) (m ∘ Sigma.fst) (Draw.width c)

def rClaim (r : Q.RHitch R) (a : Q.film.Tariff D) (c : I → Multiplier) (A B : Face)
    (T : I → Terrain Q.scope y) (i : R.Pad U) :
    (R.hub D A i).C.Obj → ℂ :=
  a.collect A B (T ∘ Sigma.fst) (Draw.width c) (Q.rMeter r U c) i

def gClaim (h : Q.GHitch K G s) (a : Q.film.Tariff D) (b : U.Branch V)
    (m : J → s.Packet → TimeGroup K) (c : J → Multiplier) (A B : Face)
    (T : J → Terrain Q.scope y) (i : G.Pad U) :
    (G.hub D A i).C.Obj → ℂ :=
  a.collect A B (T ∘ Sigma.fst) (Draw.width c) (Q.gMeter h b m c) i

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
