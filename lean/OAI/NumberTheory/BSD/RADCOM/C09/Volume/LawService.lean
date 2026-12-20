module

public import OAI.NumberTheory.BSD.RADCOM.C09.Star.Link
public import OAI.NumberTheory.BSD.RADCOM.C03.Core

namespace OAI.NumberTheory.BSD.RADCOM.C09.Sky

/-- From section geometry to all raw numerical inequalities. -/
public class LawService : Prop where
  proveLaws {W : Coh} [W.Core] [W.Scaled] {G : QGroup} {a : ℕ}
      {L : Weaver W G} {R : Rotor W G} [R.Law] [R.HasTapes]
      {S : Sky G a} [S.Basic] (h : L.Link R S) : S.Laws

end OAI.NumberTheory.BSD.RADCOM.C09.Sky
