module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Origin.Origin
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TCell.Raw

/-!
# Accessor for origin
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace TCell

lemma ready_eq : Ready = Origin.Ready := by
  rfl

lemma dark_eq : Dark = Origin.Dark := by
  rfl

lemma raw_eq (X : TCell) (C : Context) (s : Set ℝ) :
    X.raw C s = (Origin.projective X C s).val := by
  rfl

end TCell
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
