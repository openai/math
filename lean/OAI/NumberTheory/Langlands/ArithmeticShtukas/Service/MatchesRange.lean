module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Matches

/-!
# Matches on folded range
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

variable {Ξ : Galaxy g K}

def Service.MatchesRange (d : Donor K) (Q : Service g.setup L d.p)
    (r : Q.RHitch R) (a : Q.film.Tariff D) (o : Payroll D R Ξ) : Prop :=
  ∀ {p k n x i}, AbsPlan.Shows p d k → R.Salaried p n x i →
    ∀ c hd {Y}, FoldView d k x Y → (∀ z ∈ x.shape, g.d.Range g.clock d.P (Y z)) →
    o.pay p.vista c x i d hd (Ξ.refund d hd k) =
      (p.vista.factor d k) • Q.rClaim r a (fun _ => c) x.shape x.shape
        (fun _ => g.plainLag Q.scope k Y) i

lemma Service.Matches.range {d : Donor K} {Q : Service g.setup L d.p}
    {r : Q.RHitch R} {a : Q.film.Tariff D} {o : Payroll D R Ξ}
    (h : Q.Matches d r a o) : Q.MatchesRange d r a o :=
  fun v i c hd _ e _ => h v i c hd e

end OAI.NumberTheory.Langlands.ArithmeticShtukas
