module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Colors
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.Offer

/-!
# Enamel for a cup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open _root_.CategoryTheory DG

open LatticeModifications Supply Galley Hall

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type} {U : UFrame I} {V : UFrame J}
  [Serre.Available.{0}] {x : Brine K S U} {y : Brine K S V} {z : Galley.Bow x} {w : Galley.Bow y}
  {F : Face} {L : Layout S}
variable {r : Derby z w F L}
variable {g : SSP.Gate x.W y.W} {base : J → I} {core : S.Region} {Λ : Type}
  (p : SSP.Prize Λ g base core)

abbrev Chords (r : Derby z w F L) := DyeIndex → Hue (rainbow p) r.a.cell r.η

abbrev Enamel (c : Cup r) := Hue (rainbow p) r.a.cell c.j

abbrev panel (c : Cup r) (n : z.Y F L) (X) := c.j.ob (r.a.cell n X)

namespace Enamel

variable {p} {c : Cup r}

structure Gleams (v : Enamel p c) (κ : Chords p r) : Prop where
  clear : c.Clear
  nods : Nods (X := c.venue) v κ
  bright (n) : Bright c.priceC (panel c n)

end Enamel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
