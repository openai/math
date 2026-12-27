module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Course
public import OAI.NumberTheory.BirchSwinnertonDyer.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Cochain
public import Mathlib.RingTheory.Support

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand CategoryTheory
open Nat (Primes)
open scoped PowerSeries.WithPiTopology _root_.Matrix

open Filter Topology

variable {E : EC ℚ} {p : Primes} {S : Finset Primes}

/-- Inertia on Vℓ not potentially trivial, for some ℓ ≠ p. -/
def PotToric (E : EC ℚ) (p : Primes) : Prop :=
  ∃ ℓ, ℓ ≠ p ∧ ¬ (∀ᶠ g : localInertia ℚ_[p] in 𝓝 1, (E.cof.atPrime p ℓ).V.ρ g = 1)

abbrev Eligible.poise (hs : E.Eligible p S) (τ : Branch p) :
    P4.MatRep (Λ p) (GalAbs ℚ_[p]) E.cofShape :=
  (⟨_,(hs.ready_wind τ).continuous⟩ : P4.MatRep (Λ p) Γ E.cofShape).res (ratPlace p).loc

/-- The exception: potentially toric and local Iwasawa H² supported here. -/
def Eligible.Except (hs : E.Eligible p S) (τ : Branch p) (q : Ideal (Λ p)) : Prop :=
  E.PotToric p ∧ ∃ i : q.IsPrime,
    (⟨q, i⟩ : PrimeSpectrum _) ∈ Module.support (Λ p) ((hs.poise τ).toCRep.H 2)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
