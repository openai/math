module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Walk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Intertwine

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open _root_.CategoryTheory CategoryTheory P3 P2 SharedCat Surf Disk Common Hodge
open scoped SharedCat.Cut

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Realization} [R.World] {I : Type} [Finite I] [LinearOrder I]
variable {S : Sense R p I} {x y : I} {E E' : Cut Seam}
variable {ps qs : List (Cut (SBase p I))} {P P' : Cut (SBase p I)}

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Transport intertwines a map of coefficients, possibly also changing cutoffs. -/
theorem Sense.Walk.prism {j : Job p ι} {k : Job p κ}
    (w : S.Walk x y E ps j P) (z : S.Walk x y E ps k P)
    (h : j.o = k.o) {a} (e : j.X.IsEquivariant k.X a)
    {F G} (f : j.X.Prism k.X j.cx k.cx a F) (g : j.X.Prism k.X j.cy k.cy a G) (i l) :
    (∑ r, (S.walk x y E ps k P i r).prepend
      (S.pondAct (j.o.src x y) (w.src_live _)
        (Mist.red p S.n ((j.o.src F G) r l)))) =
    ∑ r, (S.walk x y E ps j P r l).append
      (S.pondAct (j.o.dest x y) (w.dest_live _)
        (Mist.red p S.n ((j.o.dest F G) i r))) := by
  exact w.prism_impl z h e f g i l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
