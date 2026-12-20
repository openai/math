module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Disintegration
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

public section
namespace OAI.NumberTheory.BSD.RADCOM.SF

class JointTheory : Prop where
  exists_disintegration (T : Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Complete] [C.FullScale] [Frame.Laws T C] :
    Nonempty (Disintegration T C)

end OAI.NumberTheory.BSD.RADCOM.SF
