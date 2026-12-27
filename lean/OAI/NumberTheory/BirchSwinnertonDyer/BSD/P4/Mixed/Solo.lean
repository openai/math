module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Model.FullValid
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed.Print.Print

/-! # Tape extraction -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed

open P2

variable {α : Type} {R : Realization} [R.World]

public lemma solo_model (M : Model R) (a : UW) (ha : M.Accepts a) {r : Reel α}
    (ok : r.OK M.Allows ((a.focus () 0).margin M.cost ())) :
    Nonempty (Tape R r a) := by
  exact Print.solo_model M a ha ok

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mixed
