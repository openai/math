module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PayrollLimit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Claim
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs

/-!
Payroll matching at visible appointments. Includes the clearing appointment.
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

/-- An eligible high-turn refund appointment. May be clearing. -/
structure AbsPlan.Shows (p : AbsPlan g K) (d : Donor K) (k : g.d.High → ℤ) : Prop where
  visit : k = 0 ∧ d = p.vista.clear ∨ Visit.high d k ∈ p.extra
  safe : p.vista.Safe d (g.d.highFold k)
  nonneg : 0 ≤ k
  mono : Monotone k
  restores : g.Fixes (d.frobs k)

def FoldView (d : Donor K) (k : g.d.High → ℤ)
    (x : Palette g.clock mainU) (Y : Col → g.clock.Color) : Prop :=
  ∀ j a, a ∈ x.shape → g.clock.fold d.p (g.d.highFold k) (x.colors j a) = Y a

variable {Ξ : Galaxy g K}

def Service.Matches (d : Donor K) (Q : Service g.setup L d.p)
    (r : Q.RHitch R) (a : Q.film.Tariff D) (o : Payroll D R Ξ) : Prop :=
  ∀ {p k n x i}, AbsPlan.Shows p d k → R.Salaried p n x i →
    ∀ c hd {Y}, FoldView d k x Y →
    o.pay p.vista c x i d hd (Ξ.refund d hd k) =
      (p.vista.factor d k) • Q.rClaim r a (fun _ => c) x.shape x.shape
        (fun _ => g.plainLag Q.scope k Y) i

end OAI.NumberTheory.Langlands.ArithmeticShtukas
