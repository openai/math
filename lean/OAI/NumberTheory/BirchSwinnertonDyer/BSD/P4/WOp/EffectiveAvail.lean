module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.MacroGlobal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CoeffAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.LocalClosure
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
variable {I : Type}

lemma effective_avail (A : Primary) (i : I) (c : ℝ) (k : A.obj.ι) :
    (WAtom.effective A i c k).op.Avail := by
  rw [WAtom.effective, WAtom.col_nil]
  exact weights_avail (1 : WW Unit) (.atom (.plus A) ()) i c
    (Coeff.DRWeights.trivial _) A.height_spec _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
