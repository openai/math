module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Derby
public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Cup for one slot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Bow x} {w : Bow y}
  {F : Face} {L : Layout S}

abbrev DyeIndex := Equiv.Perm ℕ

structure Cup (r : Derby z w F L) where
  C : DGCat.{0}
  P : DGCat.{0}
  [stableC : Stable C]
  [stableP : Stable P]
  j : Enh r.a.D C
  d : Enh r.o.D P
  u : DyeIndex → Enh C P
  bond : DyeIndex → Brand (Enh r.a.D P)
  priceC : Zone F → Price C.triCat
  priceP : Zone F → Price P.triCat

attribute [instance] Cup.stableC Cup.stableP

namespace Cup

variable {r : Derby z w F L} (c : Cup r)

abbrev venue : Venue DyeIndex := ⟨r.pier, c.C, c.P, c.j, c.d, c.u, c.bond⟩


/-- Upgrade and pin prices. -/
structure Clear : Prop where
  fits : c.venue.Fits
  plain (t : Zone F) : (r.a.price t).Display (c.priceC t) c.j.h
  upgrade (t : Zone F) : (r.o.price t).Display (c.priceP t) c.d.h
  pin (t : Zone F) (i) : (c.priceC t).Display (c.priceP t) (c.u i).h
  completeC (t) : (c.priceC t).Complete
  completeP (t) : (c.priceP t).Complete
  closeC (t s) : ∃ k, (c.priceC t).Close (c.priceC s) k
  closeP (t s) : ∃ k, (c.priceP t).Close (c.priceP s) k

end Cup

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
