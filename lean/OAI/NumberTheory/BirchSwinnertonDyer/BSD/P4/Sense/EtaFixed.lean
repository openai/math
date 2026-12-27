module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Recut
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Fixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Stitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice.SplicePull

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem stitch_attach_fixed (x y : Wrd I) (l) :
    Stitch ((S.attach x y).pull (LegTwist.slice l) S.unet)
      (S.fixed y l) (S.fixed (x*y) l) (Equiv.refl _) := by
  exact (S.attachSeed x y).property l

theorem stitch_eta_fixed (x : Wrd I) (l) :
    Stitch ((S.eta x).pull (LegTwist.slice l) S.unet)
      (S.fixed 1 l) (S.fixed x l) (Equiv.prodPUnit _) := by
  exact (S.etaSeed x).property l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
