module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Taste
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Savory

/-! The universal tagged expression. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
open P4

variable (g : Setting) (n : ℤ) (i j : Rope.Center n)

noncomputable def taste (t : g.Tags) : g.Taste n i j := by
  exact g.savory i j t

lemma taste_quality (t : g.Tags) :
    (g.taste n i j t).Quality := by
  exact g.savory_quality i j t

@[expose] noncomputable def whole : Expr g.Step (g.cell n i) (g.cell n j) :=
  ∑ t, (g.taste n i j t).expr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
