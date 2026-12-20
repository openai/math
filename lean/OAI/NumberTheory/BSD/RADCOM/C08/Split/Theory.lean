module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

/-!
# Splitting theory for rank ultralimits
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split

open Sheet

class Theory [UPTheory] : Prop where
  splitting (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [C.FullScale] [C.Sat] [Splitting C]
    (char : ℚ →+* (1 : C.Ob).End)
    {ι : Type*} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] :
    RepSplitting (UP U (fun _ => C))

end OAI.NumberTheory.BSD.RADCOM.Split
