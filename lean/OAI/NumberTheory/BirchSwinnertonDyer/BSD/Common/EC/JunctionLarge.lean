module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Vessel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Plucker
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Thrift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Main
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Arithmetic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen

/-!
Results not needing the strong BSD comparison. Existence and
uniqueness of the zeta class; generation at almost every p.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

open Function
open Filter

theorem large_determinant (E : EC ℚ) :
    ∀ᶠ p in cofinite, ∀ {S : Finset Primes} {τ : Branch p} {y b z},
      E.Kato S τ y b z → ∀ {D}, Model S (E.gear p (wind τ)) D →
        let v := ![uncurry (E.mast y τ), uncurry (E.fare p (wind τ) S • z)]
        (∃ u, wedge v u ≠ 0) ∧
          ∃ c : (Λ p)ˣ, D.Credit v (algebraMap _ (Λ p) b * c) := by
  exact Prim.mint.generates_large (hasPeer_zero Star.rank_one) P4.Basin.chosen E E.peer

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
