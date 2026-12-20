module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.Hub.Trim.Defs

/-!
# Transport of books
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.BookData

/-- Bookability is preserved through strong extension and trimming. -/
class Keep : Prop where
  strong {W V : Coh} [W.Core] [V.Core] (F : W.Strong V)
    (h : W.Bookable) : V.Bookable
  trim {W V : Coh} [W.Core] [W.Dense] [W.Trimmed] [V.Core] (F : W.Strong V)
    [F.Trim] (h : V.Bookable) : W.Bookable

end OAI.NumberTheory.BSD.RADCOM.BookData
