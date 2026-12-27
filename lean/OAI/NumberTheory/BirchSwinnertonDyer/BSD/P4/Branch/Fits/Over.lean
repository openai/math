module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Accessor

/-!
# Support of branch removal
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace Branch

variable {C : Context} {X Y : Ribbon} {b : Branch}

lemma Fits.remove_over (h : b.Fits X Y) (hx : X.Valid C) (hy : Y.Valid C) :
    (Ribbon.remove C X Y b).Over (C.inBlock (X.axes C)) := by
  rw [remove_eq]; exact h.removal_over hx hy

end Branch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
