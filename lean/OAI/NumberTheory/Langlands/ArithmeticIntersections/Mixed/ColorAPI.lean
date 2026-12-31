module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-!
# Offset completion on active spindles: theorem interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

/-- Assembly theorem: from active spindles to emitter tapes with colors. -/
class ColorTheory : Prop where
  close {R : Arith} [R.Ambient] {s : Spindle R} {A : Palettes R} {S} {r} :
    s.Valid A S r → A.Good S → s.Closes A S r

theorem Spindle.Valid.closes [ColorTheory] [R.Ambient] {s : Spindle R}
    {A : Palettes R} {S} {r} (hs : s.Valid A S r) (hA : A.Good S) :
    s.Closes A S r :=
  ColorTheory.close hs hA

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
