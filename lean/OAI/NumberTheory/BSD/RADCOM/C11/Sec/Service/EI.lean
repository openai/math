module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11

class SectionEI : Prop where
  good
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ) :
    (g.dLat A).EIGood (g.euler A)

end OAI.NumberTheory.BSD.RADCOM.C11
