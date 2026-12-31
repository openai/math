module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hall.Venue

/-!
# Lift: palette lift data for a leg
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate

open CategoryTheory DG
open Hall

structure Lift {I : Type} (X Y : Venue I) where
  c : Enh X.C Y.C
  p : Enh X.P Y.P
  yellow : I → Brand (Enh X.C Y.P)
  blue : Brand (Enh X.A Y.C)
  mint : Brand (Enh X.O Y.P)

namespace Lift

variable {I : Type} {X Y : Venue I}

/-- Assemble the passport using the given leg. -/
abbrev withLeg (f : Lift X Y) (g : Leg X.toPier Y.toPier) : Passport X Y :=
  ⟨g, f.c, f.p, f.yellow, f.blue, f.mint⟩

abbrev ofPassport (f : Passport X Y) : Lift X Y :=
  ⟨f.c, f.p, f.yellow, f.blue, f.mint⟩

end Lift

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate
