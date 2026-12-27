module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.AwayImpl

/-!
# Availability of arbitrary away-sector operations on unary words
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
open P2

variable {p : Nat.Primes} {I : Type} {x y : Wrd I}

lemma pin_availAt {a : WAtom x y} {i : I} {v : Place ℚ} {s}
    (h : a.WFAt p) (k : a.key = .pin i v s) (hd : 0 ≤ a.cost)
    (hx : x.axes ⊆ {i}) (hy : y.axes ⊆ {i}) :
    (atom a).AvailAt p := by
  exact Impl.pin_availAt h k hd hx hy

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
