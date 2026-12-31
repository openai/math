module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Score
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow

/-! Tensor scores add. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
open scoped Ac
variable {R : Arith} {v : R.Place} {s : Specialization v} [s.Good]
variable {A A' B B' : R.Bundle} {f : Mor A.obj A'.obj} {g : Mor B.obj B'.obj}
  {X : A.Cut} {Y : B.Cut} {d e : ℝ}

lemma Scores.right (h : s.Scores A A' f X d) (B : R.Bundle) (Y : B.Cut) :
    s.Scores (A.tensor B) (A'.tensor B) (f ▷ₐ B.obj) (X.tensor Y) d := by
  intro a b p q
  rw [sp_tensor, ←v.lftMap_reduce a b A B A', v.lftMap_ker]
  exact inf_le_of_left_le (v.lft_mono _ _ _ _ (h p q))

lemma Scores.left (k : s.Scores B B' g Y e) (A : R.Bundle) (X : A.Cut) :
    s.Scores (A.tensor B) (A.tensor B') (A.obj ◁ₐ g) (X.tensor Y) e := by
  intro a b p q
  rw [sp_tensor, ←v.rgtMap_reduce a b A B B', v.rgtMap_ker]
  exact inf_le_of_right_le (v.rgt_mono _ _ _ _ (k p q))

lemma Scores.tensor (h : s.Scores A A' f X d) (k : s.Scores B B' g Y e) :
    s.Scores (A.tensor B) (A'.tensor B') (f ⊗ₐ g) (X.tensor Y) (d+e) := by
  rw [←wr_seq_wl]
  apply (h.right B Y).comp (k.left _ ((A.map A' f).push X))
  simp [Sb.push_tensor]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
