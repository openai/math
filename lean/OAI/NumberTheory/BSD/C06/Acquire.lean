module

public import OAI.NumberTheory.BSD.C04.Milestone
public import OAI.NumberTheory.BSD.C05.GeoMark.Defs
public import OAI.NumberTheory.BSD.C06.Marked.Spec
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear

@[expose] public section

namespace OAI.NumberTheory.BSD.C06

variable [RFClosed]

/-- In a common arithmetic system, obtain:

* the separating and binary data,
* marked full packet systems (arbitrarily many axes, factor one,
  uniform bound) for the given curve, with markers of its type,
* quaternionic probes on the neutral category.
-/
def Milestone (X : Case) : Prop :=
  ∃ S : ArithSys, S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧
    Marked S X.E (geoMarkAlg X.E .E) ∧
    ∃ P : Probes X.E S.A.N, P.Good S.k.N

class Acquire : Prop where
  acquire (X : Case) : C04.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C06
