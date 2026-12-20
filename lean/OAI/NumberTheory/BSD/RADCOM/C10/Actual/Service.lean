module
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Masked
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open C09 Sheet

class Service : Prop where
  /-- A Kit realization system on the given arithmetic category. -/
  exists_room [UPTheory] {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (R : Rotor W G) [R.Law] [R.HasTapes]
      (L : Weaver W G) [L.Masked] (S : Sky G a) [S.MatrixLaw] (h : L.Link R S) :
    ∃ r : Room W G a, r.Φ = R.action ∧ r.Good

end OAI.NumberTheory.BSD.RADCOM.C10.Room
