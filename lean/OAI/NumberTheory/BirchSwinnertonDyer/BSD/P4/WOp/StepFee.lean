module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp.RollFee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.InsertAvail
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RollbackImpl

/-! Availability of shifting a cutoff, with leg fee bounded by weights -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
variable {I : Type}

lemma rollFee_avail {a : Letter} (i : I) {c d : ℝ} {n : ℕ} {r s : ℤ}
    (hw : a.prim.obj.DRWeights r s)
    (h : (a.Before c d ∧ (n:ℤ) = s) ∨ (a.Before d c ∧ (n:ℤ) = r)) :
    (rollFee a i c d n).Avail := by
  exact rollFee_impl i hw h

lemma rollFee_height_avail {a : Letter} (i : I) {c d : ℝ}
    (h : a.Before c d ∨ a.prim = Primary.tate) :
    (rollFee a i c d a.height).Avail := by
  exact rollFee_height_impl i h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
