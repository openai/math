module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Right
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta

/-! # Splicing with optional background -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 Patch

variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

@[instance_reducible]
def addOn (x : Wrd I) : ∀ bg : Option (Wrd I),
    Splice (S.sky (bg.getD 1)) (S.sky (x.onRight bg)) (S.basis x)
  | none => S.eta x
  | some y => S.attach x y

variable (x y : Wrd I)
@[simp] lemma addOn_none : S.addOn x none = S.eta x := rfl
@[simp] lemma addOn_some : S.addOn x (some y) = S.attach x y := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
