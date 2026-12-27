module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Core
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning

/-!
# Accessing the nominal awning construction
-/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

lemma truss_eq {C : Context} (P : Pool C) (Y : Primary) :
    truss P Y = (Backdrop.Nominal.brace P Y).awning := by
  exact (Backdrop.Nominal.realization P Y).eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
