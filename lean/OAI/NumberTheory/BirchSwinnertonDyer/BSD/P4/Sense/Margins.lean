module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Flex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Furl.Furl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Entails
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Place

/-!
# Width test with any local weight bounds

At the given sensor, we can take the actual weight intervals instead
of the coefficients' uniform bounds. Indeed we have used this inertia
argument for the uniform version in the first place.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory LegTwist
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
    (m : Furl.Margins p) (x : Wrd I)

theorem sliceFrame_margins :
    SliceFrame (RΓ (S.X x)) (x.bias m.hi) (-x.bias m.lo) FrameRule := by
  intro l
  exact { S.frame x l with toInertia := S.slice_inertia_margin x l m }

theorem flex_margins :
    Flex (RΓ (S.X x)) true (fun s => s.val.Capped) (x.bias m.hi) (-x.bias m.lo) :=
  ((S.sliceFrame_margins m x).flex Pays.seam).upgrade (S.adjustable x)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
