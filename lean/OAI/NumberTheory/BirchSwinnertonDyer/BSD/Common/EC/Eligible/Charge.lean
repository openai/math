module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Def
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll

/-!
# Payment on an Euler system
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {S : Finset Primes}
variable {y : E.cofShape → ℤ} {w : Γ → E.cofShape → Λ p}
variable {D : Screen (Λ p) (Γ × E.cofShape)}

lemma Eligible.euler_payment (hs : E.Eligible p S) (hy : E.Vane (sign τ) y)
    (hw : Patch.Euler S (E.cof.act p) τ w) (hd : Model S (E.gear p (wind τ)) D)
    (v : Ideal (Λ p)) [v.IsPrime] (opener : Opener (E.cof.act p) (sign τ))
    (hv : (p.val : Λ p) ∈ v → Vertical (E.cof.act p) (sign τ)) :
    Pay v.primeCompl (wedge (E.columns S τ y w)) D.psi := by
  have ey : algebraMap ℤ_[p] (Λ p) ∘ (fun i => (y i : ℤ_[p])) =
      (fun i => (y i : Λ p)) := funext fun _ => map_intCast _ _
  rw [columns, mast, ← ey, ← till_residueField]
  refine cyclotomic_divisibility E.card_shape (E.patch_frame hs.mem hs.degree _)
    opener hw hd _ (hy.fixed p) _ fun h => hv ?_
  rwa [← v.ker_algebraMap_residueField, RingHom.mem_ker, map_natCast]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
