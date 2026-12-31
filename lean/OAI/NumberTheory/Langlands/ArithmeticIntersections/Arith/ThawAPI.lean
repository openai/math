module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tile
public import OAI.NumberTheory.Langlands.InkLaw

/-!
# Despecialization theorem interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

open Law

/-- Reflection of Ink certificates on tiled torsions. -/
class ThawAPI : Prop where
  reflects {R : Arith} [R.Ready] (s : (Map.id R).Spec)
    (r : R.Radix) (T : (Map.id R).Disj) :
    r.Tiled ((Map.id R).disjIncl T) → len _ T = 1 → Ink.Reflects s.ratAct.toBiAF T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
