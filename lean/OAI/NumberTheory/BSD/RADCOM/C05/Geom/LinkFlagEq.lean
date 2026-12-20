module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.LinkFlag

/-!
# Flag via canonical link
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness


variable {C D : Sheet} [C.Length] [C.Complete] [D.Length] [D.Complete]
variable (M : C.Map D) [M.PP] {X : C.Ob}


theorem link_flagTo (d : M.Dom X) (x : X.Flag) :
    (M.link X).flagTo (M.ob X) x = M.flag X x :=
  congrArg (M.ob X).ofCuts (funext fun t => M.link_cut d (x.atCut_le t))


end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
