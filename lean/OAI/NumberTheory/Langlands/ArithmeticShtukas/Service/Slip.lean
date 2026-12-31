module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Setup

/-!
Receipt slips for claims.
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

open Rush.Film Lab

variable {y : ℕ → g.setup.QuakeShape}
variable {r : Q.RHitch R} {h : Q.GHitch K G s}

abbrev RSlip (α : r.Guide) (a : Q.film.Tariff D) (c : I → Multiplier)
    (A B : Face) (T : I → Terrain Q.scope y) (i : R.Pad U) (v : ℝ) :=
  a.Slip α R.buttons Q.dials g.dimensions A B (Draw.after U) (fun _ => ())
    (T ∘ Sigma.fst) (Draw.width c) i v

abbrev GSlip (α : h.Guide) (a : Q.film.Tariff D) (b : U.Branch V)
    (m : J → s.Packet → TimeGroup K) (c : J → Multiplier)
    (A B : Face) (T : J → Terrain Q.scope y) (i : G.Pad U) (v : ℝ) :=
  a.Slip α G.buttons Q.dials g.dimensions A B (b.trans (Draw.after V)) (m ∘ Sigma.fst)
    (T ∘ Sigma.fst) (Draw.width c) i v

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
