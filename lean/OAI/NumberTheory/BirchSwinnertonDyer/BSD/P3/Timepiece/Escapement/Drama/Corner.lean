module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Bough
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Escapement.Glasses.Corner

/-!
# Low-corner separation (API)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P3.Timepiece.Escapement

open Refinement P2

variable {R : Realization} {p c : Nat.Primes} {z : ℝ} {n : ℕ}
variable {I J : Type}

open Ramp Trio

namespace Drama

variable [R.World] [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)
variable (box : I → Seg)
variable (w : I → Wet R p) (i : I)

theorem cornerLaw : A.CornerLaw B box w i := by
  exact Glasses.lowCorner A B ⟨w, i, box⟩

end Drama

end BSD.P3.Timepiece.Escapement

end OAI.NumberTheory.BirchSwinnertonDyer
