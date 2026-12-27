module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr

/-!
# Representation of sections in sound boxes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX.Box

lemma SoundG.repr {C : Context} {W : WX C} {x : W.Box} {g} (h : x.SoundG g) :
    (reps _).essImage (x.secG g) := by
  exact h.blank.pm.repr h.conc

end WX.Box
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
