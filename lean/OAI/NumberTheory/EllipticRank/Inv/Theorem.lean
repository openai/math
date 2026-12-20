module

public import OAI.NumberTheory.EllipticRank.Inv.Bank
import OAI.NumberTheory.EllipticRank.Inv.BookReduction
import OAI.NumberTheory.EllipticRank.Inv.Lock
import OAI.NumberTheory.EllipticRank.Inv.Game.Draft
import OAI.NumberTheory.EllipticRank.Inv.Execute.Close

namespace OAI.NumberTheory.EllipticRank.Inv.Palette

/-- Inventory pricing theorem:
a bank realizing the wallet laws implies simultaneous
prices and heights for every small set of tickets. -/
public theorem inventory {P : Palette} {E : P.Extra} (W : P.Bank E) :
    P.Contract E := by
  refine of_books (fun B => ?_)
  by_contra bad
  obtain ⟨s⟩ := W.seal B
  obtain ⟨_,r⟩ := Book.threat bad
  exact s.deny r

end OAI.NumberTheory.EllipticRank.Inv.Palette
