module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

/-!
# Pole height of a letter

This is max(−lo,hi), and may be zero (unlike height).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open Classical in
def Primary.hi (A : Primary) : ℤ :=
  if A.obj.DRWeights 0 0 then 0 else A.height

lemma Primary.hi_le_height (A : Primary) : A.hi ≤ A.height := by
  unfold hi
  split <;> omega

def Letter.poleHeight (a : Letter) : ℝ := a.prim.hi

lemma Letter.poleHeight_nonneg (a : Letter) : 0 ≤ a.poleHeight := by
  unfold poleHeight Primary.hi
  split <;> positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
