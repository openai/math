module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Optic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.OpticImpl

/-! API for rim optics (see OpticAccessor). -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory
namespace BSD.P4.Basin

noncomputable def optic (B : Basin)
    {C : Type*} [Category* C] [Abelian C]
    (J : Air B.R ⥤ C) [J.Additive] (p : Rect.Site) :
    B.Optic J p :=
  B.opticImpl J p

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
