module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WaltzSquare

/-!
# Flight on two legs at light budgets

See `WaltzCore` for definitions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open _root_.CategoryTheory CategoryTheory SharedCat P2 Log Bead

namespace Waltz
variable {C : Context} {W : WX C} (w : W.Waltz) {V : Primary}

/-- Finite test of leg movement. Proof strategy:
`BillRow` and `read_bead` when budget bounded; then via the step to
a single-index spot, `BillStep`, and compatibility of wefts and gauges.
-/
theorem square (j : w.Ticket V) (i : W.α) (p : Nat.Primes)
    (u : Module.Dual ℚ_[p] (V.dR p)) :
    mkron (((w.a.bead i).S w.a.n).finite p).proj
        (((w.b.bead i).jetD V p w.b.n).row u).matrix *
      ((w.moveMatrix j i).map (C.R.af p)) =
    mkron (((w.a.bead i).jetD V p w.a.n).row u).matrix
      (((w.b.bead i).S w.b.n).finite p).proj := by
  exact w.square_light j i p u

end Waltz
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
