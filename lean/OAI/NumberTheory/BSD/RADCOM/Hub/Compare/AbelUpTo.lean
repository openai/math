module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Trans
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs

/-!
Abel extension theorem up to isomorphism (avoids
object injectivity).
-/
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

public class AbelUpToTheory : Prop where
  extend {C D E : Sheet} [C.Tensor] [C.Rectangle] [C.PureRects]
      [D.Ab] [D.Tensor] [D.Rectangle] [D.Biexact]
      [E.Ab] [E.Tensor] [E.Rectangle] [E.Biexact]
      (j : C.Map D) [j.Total] [j.PP] [j.Embeds] [j.Spans] [j.Sym] [j.Rect]
      (k : C.Map E) [k.Total] [k.PP] [k.Sym] [k.Rect] :
    ∃ (F : D.Map E) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (η : (F.comp j).Trans k),
      η.IsIso ∧ η.Monoidal ∧ η.Respects

end OAI.NumberTheory.BSD.RADCOM.Sheet
