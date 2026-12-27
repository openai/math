module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Schedule
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Mint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API

/-!
# Fixed data, now with a reference curve

From the primitivity input for E we can arrange the schedules
for all the curves together, using a single enlarged
exceptional set throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open P4 SampleSeed Filter

open scoped Classical

structure Basket (E : EC ℚ) (B : Basin) (S : Finset Primes) (I : Finset (EC ℚ)) where
  U : Office S
  t (A : I) : A.val.Earn B S U
  mem : E ∈ I
  stamp : ∀ p ∉ U.away, E.Stamped p

variable {E : EC ℚ} {B : Basin} {S : Finset Primes} {I : Finset (EC ℚ)}

def Basket.base (b : Basket E B S I) : I := ⟨E,b.mem⟩

variable {R : Prop}

theorem Mint.basket (h : E.Mint) (B : Basin) (hE : E ∈ I)
    (hs : ∀ A ∈ I, (ell A).Here S ∧ A.HasPeer)
    (k : Basket E B S I → R) : R := by
  apply Earn.start B I (hs E hE).1.1 (fun A hA => (hs _ hA).1.2) h
  exact fun U hc t => k ⟨U,fun A => t _ A.property (hs _ A.property).2,hE,hc⟩

theorem Mint.twin (h : E.Mint) (B : Basin) (he : E.HasPeer) {A : EC ℚ} (ha : A.HasPeer)
    (k : ∀ S I, A ∈ I → Basket E B S I → R) : R := by
  obtain ⟨S,e,a⟩ := ((ell E).eventually_here.and (ell A).eventually_here).exists
  apply h.basket B (Finset.mem_insert_self ..) _ (k S {E,A} (by simp))
  simpa using And.intro (And.intro e he) (And.intro a ha)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
