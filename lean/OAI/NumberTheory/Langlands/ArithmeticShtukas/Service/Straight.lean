module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tips
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lags.FreshIndependence
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs

/-!
Pure lag billing. Step-test and trial universality.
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

variable (d : Donor K) (h : Q.GHitch K G s) (a : Q.film.Tariff D)

/-- The pure lag bill, without assuming freshness. -/
def straight (c : I → Multiplier) (p : Spark g) (i : G.Pad U)
    {J : Type} {V : UFrame J} (b : U.Branch V) (k : J → s.Packet → ℤ) :
    (G.hub D p.face i).C.Obj → ℂ :=
  Q.gClaim h a b (fun j => d.frobs (k j)) (c ∘ b.base) p.face p.face
    (fun j => g.plainLag Q.scope (k j ∘ s.pack) p.colors) i

def tips : Tips D G where
  read {_} {U} c p i :=
    Q.straight d h a c p i (Lags.schedule U (fun _ => Classical.ofNonempty)) Sigma.snd

def Step : Prop :=
  ∀ {I : Type} {U : UFrame I} (c : I → Multiplier) {p : Spark g} {i : G.Pad U},
    p.Short → G.GApt (p.ramp I) i →
      Lags.StepTest (fun {_ _} b k => Q.straight d h a c p i b k)

def Trial : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J} (c : I → Multiplier)
    {p : Spark g} {i : G.Pad U} {b : U.Branch V} {k},
    p.Short → G.GApt (p.ramp I) i → Lags.Fresh b k →
      (Q.tips d h a).read c p i = Q.straight d h a c p i b k

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
