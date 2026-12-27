module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Tags
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting.Raw


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting

open CategoryTheory P4

variable (g : Setting)

noncomputable def bridge : Rope.Bridge g.P g.route g.W := by
  exact g.splice

lemma bridge_quality : g.bridge.Quality := by
  exact g.splice_quality

variable {C : Type*} [Category* C] [Preadditive C]

lemma bridge_valid {X : g.Brine C} (l : X.Laws) : g.bridge.Valid X := by
  exact g.splice_valid l

lemma raw (X : g.Brine C) (l : X.Laws) (hs : X.Split) (n : ℤ) (i j : Rope.Center n) :
    (g.bridge.sys X).run ((Rope.program g.P).delta .p n) i j = (g.whole n i j).eval X.val := by
  exact pivot X l hs n i j

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Long.Setting
