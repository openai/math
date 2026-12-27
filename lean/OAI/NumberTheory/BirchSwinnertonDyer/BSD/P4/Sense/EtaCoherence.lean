module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Stitch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Etale

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem stitch_attach_eta (x y : Wrd I) :
    Stitch (S.attach x y) (S.eta y) (S.eta (x*y)) (Equiv.refl _) := by
  exact S.stitch_eta_impl x y

theorem eta_one_out (k hk a) :
    (S.eta 1).out k hk a = (Sat.id _).relax (S.net.cost k).2 := by
  exact S.eta_one_impl k hk a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
