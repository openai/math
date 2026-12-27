module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.TwillDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Entire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Model
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Twill.Weave.Noon.Noon

/-!
# Twill API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Twill

open Nat (Primes)
open Patch Common _root_.Matrix Matrix
open Module hiding Finite

variable {E : EC ℚ} {p : Primes} {S : Finset Primes}
variable {y : E.cofShape → ℤ} {j : Warp p}
local notation "K" => ℚ_[p]
local notation "R" => ℤ_[p]
local notation "T" => (insert p S)

/-- The one-curve specialization; independent of P7. Price both
the zeta element (omissions T) and the BSD factor with respect to S. -/
theorem single_corner {z : Γ → E.cofShape → R} {b : R}
    (off : p ∉ S → E.GoodAt (ratPlace p)) (h : E.Eligible p T) (hy : E.Vane 1 y)
    (hz : Relative T (E.cof.act p) z) (hb : b ≠ 0)
    (hp : E.Pass y j 1 (fun g i => j.base (z g i)) (j.base b * E.twS T (fun _ => 1)))
    (rk : E.rank = 0 ∨ E.entireL 1 ≠ 0) :
    E.rank = 0 ∧ E.cof.Full p ∧
      (LinearIndependent K (pairCols (E:=E) y z) ↔ E.entireL 1 ≠ 0) ∧
      (E.entireL 1 ≠ 0 → ∃ q : ℚ, q ≠ 0 ∧
        padicValRat p q = E.cof.Mag T p (pairCols (E:=E) y z) - (b.valuation : ℤ) ∧
        E.entireL 1 = (q : ℂ) * E.B) := by
  exact Weave.Noon.corner off h hy hz hb hp rk

end BSD.P6.Twill

namespace BSD.Common.EC

lemma cof_retains (E : EC ℚ) (p : Nat.Primes) : E.cof.Rigid p := by
  exact (P6.Twill.Weave.reaches_ec E p).rigid

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
