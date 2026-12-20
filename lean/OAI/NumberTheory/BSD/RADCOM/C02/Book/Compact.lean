module
public import OAI.NumberTheory.BSD.RADCOM.C02.Book.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs

/-!
# Limits of books
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.BookData

open Filter Sheet

universe u

/-- Bookability survives limit. -/
class Compact : Prop where
  limit {ι : Type u} [Small.{1} ι] [UPTheory]
    {U : Ultrafilter ι} [FreeUl U]
    {W : ι → Coh} [∀ i, (W i).Core]
    {V : Coh} [V.Core]
    (L : Coh.Limit U W V) (h : ∀ᶠ i in U, (W i).Bookable) :
    V.Bookable

end OAI.NumberTheory.BSD.RADCOM.BookData
