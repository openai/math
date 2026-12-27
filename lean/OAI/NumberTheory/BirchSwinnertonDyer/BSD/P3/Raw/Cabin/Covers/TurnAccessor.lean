module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.PinTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.PinTurn
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Heave

/-! # Local shift implementation accessor -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers

variable {C : P4.Context} {b : Cabin C} {D : Sheet C} {a : Spokes}

lemma turn_eq_capstan (h : b.Covers D a) (A c p n k) :
    h.turn A c p n k = (h.capstan p n (A.pitch c) k).hom := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Covers
