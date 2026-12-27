module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wrd

/-!
# Letter height
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter

def height (a : Letter) : ℕ := a.prim.height

lemma one_le_height (a : Letter) : 1 ≤ a.height := a.prim.one_le_height

lemma height_pos (a : Letter) : 0 < a.height := a.one_le_height

@[simp] lemma height_dual (a : Letter) : a.dual.height = a.height := rfl
@[simp] lemma height_plus (A : Primary) : (plus A).height = A.height := rfl
@[simp] lemma height_minus (A : Primary) : (minus A).height = A.height := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Letter
