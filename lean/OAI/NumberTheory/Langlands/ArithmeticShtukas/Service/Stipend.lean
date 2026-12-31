module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Straight
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Slip
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Receipts required at fresh lags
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

abbrev pureSlip (d : Donor K) (α : h.Guide) (a : Q.film.Tariff D)
    (p : Spark g) (i : G.Pad U) (b : U.Branch V) (k : J → s.Packet → ℤ)
    {M : Type} {Y : UFrame M} (n : V.Branch Y) (w : M → ℝ) (r : ℝ) :=
  a.Slip α G.buttons Q.dials g.dimensions p.face p.face (b.trans n)
    (fun j => d.frobs (k (n.base j)))
    (fun j => g.plainLag Q.scope (k (n.base j) ∘ s.pack) p.colors) w i r

def Stipend (d : Donor K) (α : h.Guide) (a : Q.film.Tariff D) : Prop :=
  ∀ {I J M : Type} {U : UFrame I} {V : UFrame J} {Y : UFrame M}
    {p : Spark g} {i : G.Pad U} {b : U.Branch V} {k : J → s.Packet → ℤ}
    {n : V.Branch Y} {w},
    p.Short → G.GApt (p.ramp I) i → Lags.Fresh b k → n.Far w →
    ∃ r, Q.pureSlip d α a p i b k n w r

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
