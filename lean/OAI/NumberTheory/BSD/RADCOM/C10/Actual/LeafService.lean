module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Masked
public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Rounded
public import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomGood

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Room
open C09 Sheet

class Actual {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a) : Prop
    extends QueryLaw r, TrialLaw r, Rounded r where
  stable (x y k b) : (r.kit x).passiveWindow k b = (r.kit y).passiveWindow k b
  diag (x y k l b b' p) :
    (r.kit x).passive k l b b' p = (r.kit y).passive k l b b' p

class LeafService : Prop where
  actual {W : Coh} [W.Core] [W.Scaled] {G : QGroup} (hG : G.Full)
      {a : ℕ} (R : Rotor W G) [R.Law] [R.HasTapes]
      (L : Weaver W G) [L.Masked] (S : Sky G a) [S.Basic] (h : L.Link R S) :
    ∃ r : Room W G a, r.Φ = R.action ∧ r.sky = S ∧ r.Actual

end OAI.NumberTheory.BSD.RADCOM.C10.Room
