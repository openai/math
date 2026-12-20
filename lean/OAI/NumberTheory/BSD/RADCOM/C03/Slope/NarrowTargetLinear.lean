module
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowTarget
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

variable {C D : Sheet} [D.Ab] (F : C.Map D)
    {P : D.Ob → Prop} [Wide P] (h : ∀ X, P (F.ob X))
    {K : Type*} [Field K] [C.Linear K] [D.Linear K]

instance [F.Linear K] : (F.narrowTarget h).Linear K where
  sca X a d := Arr.widen_injective (Linear.sca (F := F) X a d)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
