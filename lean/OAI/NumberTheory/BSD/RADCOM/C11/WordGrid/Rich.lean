module
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Extras
public import OAI.NumberTheory.BSD.RADCOM.Cat.FreeUl

namespace OAI.NumberTheory.BSD.RADCOM.C11.GridRich
open Sheet

universe u

public class Service [UPTheory] : Prop where
  rich {ι : Type u} [Small.{1} ι] (U : Ultrafilter ι) [FreeUl U] (N : Sheet)
      [N.Tensor] [N.Rectangle] [N.Length] [N.ProductLength] [N.Reg]
      [N.Linear KB] [N.Compatible KB]
      (h : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1) :
    GridRich (UP U (fun _ => N))

end OAI.NumberTheory.BSD.RADCOM.C11.GridRich
