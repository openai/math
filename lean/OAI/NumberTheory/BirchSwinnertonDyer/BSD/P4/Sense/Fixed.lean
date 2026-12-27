module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Scalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SliceSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SkyAccessor

/-!
# Fixed-leg étale comparisons

These compare to the scalar refinement, i.e., also clearing legs.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)

theorem exists_fixed (x : Wrd I) :
    ∃ η : ∀ l, Splice S.scalar (S.sliceSky x l) (S.grid x l),
      ∀ {l m} (h : l ≤ m) k hl hm a, ((η m).out k hm a).prepend
        (LegTwist.promote (S.X x) h) = (η l).out k hl a := by
  exact S.good_sky x

@[expose] def fixed (x : Wrd I) (l : I → Leg) :
    Splice S.scalar (S.sliceSky x l) (S.grid x l) :=
  (S.exists_fixed x).choose l

theorem promote_fixed (x : Wrd I) {l m} (h : l ≤ m) (k hl hm a) :
    ((S.fixed x m).out k hm a).prepend (LegTwist.promote (S.X x) h) =
      (S.fixed x l).out k hl a :=
  (S.exists_fixed x).choose_spec h k hl hm a

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
