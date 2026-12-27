module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.EffectiveAvail
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Eta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.AddOnDisplay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Zone

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
open P2 P3 SharedCat
variable {R : Realization} [R.World] {p : Nat.Primes}
variable {I : Type} [Finite I] [LinearOrder I] (S : Sense R p I)
variable (A : Primary) (i : I) (c : ℝ)

lemma evalX_effective_impl (k : A.obj.ι) (m) (hm)
    {d} (h : STw.ofTT p (WAtom.effective A i c k).op.cost ≤ d)
    (he : (S.net.cost m).val ≤ d) :
    ((WAtom.effective A i c k).op.evalX S).relax h =
      ((S.eta (.ins (.plus A) i c)).back m hm k).relax he := by
  have hk : (WAtom.effective A i c k).op.Single .glob := by simp [WAtom.op]
  have hd := hk.display_glob (WOp.effective_avail A i c k |>.ready S) (ps := []) 1
  have eq : (WAtom.effective A i c k).op.testMat p S.n 1 = Coord.col _ k := by
    simp [WOp.testMat,WAtom.op]
    exact Coord.map_col ..
  rw [eq] at hd
  refine (hd.relax h).unique ((displayX_iff.mp ?_).relax he) S.bright_nil
  exact S.displayX_addOn_back _ none m hm k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
