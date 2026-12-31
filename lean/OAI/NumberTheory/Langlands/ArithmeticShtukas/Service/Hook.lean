module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Traffic
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Hitch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Flyable
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ShiftChains
public import OAI.NumberTheory.Langlands.UFrame.Branch.Far

/-!
# Hooking a service to horizontal campaigns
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

namespace Service

variable {g' : FieldSetup F} {p : Nat.Primes} (Q : Service g' L p)

abbrev RHitch (R : RGov g K L) :=
  Rush.Hitch Unit R.year Q.film.year

abbrev GHitch (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    (G : GGov g L) (s : Stage g.d.N) :=
  Rush.Hitch (s.Packet → TimeGroup K) G.year Q.film.year

/-- Relay for flights to regular poses followed by inspection at the
actual terminal donor. Only needed on soaring, with the given restoring
donor, and at sufficiently wide terminal width motion. -/

def Relay (d : Donor K) (u : Traffic R G s) (S : Finset Nat.Primes)
    (r : Q.RHitch R) (h : Q.GHitch K G s) : Prop :=
  ∀ {I J M : Type} {U : UFrame I} {V : UFrame J} {Z : UFrame M}
    {b : U.Branch V} {c : V.Branch Z} {w} {q},
    g.Soars S s b q → q.d = d → c.Far w →
    (u.fly b q.motion).Chains (r.shift c (fun _ => ()) w)
      (h.shift (b.trans c) (q.motion ∘ c.base) w)

end Service
end OAI.NumberTheory.Langlands.ArithmeticShtukas
