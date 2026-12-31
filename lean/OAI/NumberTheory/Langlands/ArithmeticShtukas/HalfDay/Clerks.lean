module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Townhall.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.Spots
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Service
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkClosure

/-!
Clerical services at the slot (closure).
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open _root_.Filter LatticeModifications
open scoped AG.Concrete Concrete
variable [Zenith]

theorem HalfDay.clerks : ∀ᶠ t in HalfDay.season, ∀ (p : Townhall t.W.toAgora t.c)
    d hd (W : ℝ) (h : 1 ≤ W),
      ((p.slot d hd).booth h).Clerk (t.c.emblem (t.W.scope d hd)) := by
  have := Author.clerkLaw
  filter_upwards [HalfDay.mailbox] with t letters p d hd W h
  exact ((letters p d hd).support (Rush.boothHours h)).folio.clerk

end OAI.NumberTheory.Langlands.ArithmeticShtukas
