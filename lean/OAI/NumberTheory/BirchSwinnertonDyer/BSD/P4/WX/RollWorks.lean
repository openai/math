module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.RollFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Compensation

/-!
# Rolling back cutoff steps

`works_height`: for a step from c to d, get the operation
d to c with the identity matrix, at leg fee
given by the band between the cutoffs times height.
(See also `Shift` for refining in some cases.)
For Tate we also allow reversed endpoints, with negative fee.

On the coated word the compensated cutoff reversal gives the rollback,
with the extra Tate letters held fixed. For Tate itself a weave suffices
in either endpoint order.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} (W : WX C)

lemma works_height (hb : W.b.Light) (a : Letter) (j : W.I)
    {c d : W.α → ℝ} (hc : Lin W.b.u c) (hd : Lin W.b.u d)
    (hh : (∀ i, a.Before (c i) (d i)) ∨ a.prim = Primary.tate) :
    W.station.Works .glob (a.height • LegTwist.oneLeg j (ClosedLeg.run hb a hc hd))
      (fun i => WOp.rollFee a j (c i) (d i) a.height) := by
  exact Rucksack.works_height hb a j hc hd hh

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
