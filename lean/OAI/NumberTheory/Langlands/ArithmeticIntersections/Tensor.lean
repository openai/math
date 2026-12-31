module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Amplification of tapes (data)

By tensoring on the **left** with a bundle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Amplify a tape source by a tensor factor on the left. -/
@[instance_reducible]
def TapeSource.amplify (t : TapeSource R) (A : R.Bundle) : TapeSource R where
  T w := A.tensor (t.T w)
  mult := A.rank * t.mult

/-- Amplify a tape by a tensor factor on the left. Use a neutral bundle of positive rank. -/
@[instance_reducible]
def Tape.amplify (t : Tape P L) (A : R.Bundle) : Tape P L where
  toTapeSource := t.toTapeSource.amplify A
  uses := t.uses
  S B w := A.tensor (t.S B w)
  ev B w := A.obj ◁ₐ t.ev B w
  res B C w := A.obj ◁ₐ t.res B C w
  radT p u w := A.obj ◁ₐ t.radT p u w
  radS p B u w := A.obj ◁ₐ t.radS p B u w
  cross p B C w a b :=
    (tAssoc ..).hom ≫ₐ A.obj ◁ₐ t.cross p B C w a b ≫ₐ (tAssoc ..).inv

private lemma map_amplify (A X Y : R.Bundle) (f : Mor X.obj Y.obj) :
    (A.tensor X).map (A.tensor Y) (A.obj ◁ₐ f) = A.gen ◁ₐ X.map Y f := by
  rw [Arith.Bundle.map_tensor, Arith.Bundle.map_aid]

variable (t : Tape P L) (A : R.Bundle)

theorem Tape.evG_amplify (B : Box L) (w : ℝ) :
    (t.amplify A).evG B w = A.gen ◁ₐ t.evG B w :=
  map_amplify A (t.T w) (t.S B w) (t.ev B w)

theorem Tape.resG_amplify (B C : Box L) (w : ℝ) :
    (t.amplify A).resG B C w = A.gen ◁ₐ t.resG B C w :=
  map_amplify A (t.S B w) (t.S C w) (t.res B C w)

theorem Tape.radTG_amplify (p : Nat.Primes) (u w : ℝ) :
    (t.amplify A).radTG p u w = A.gen ◁ₐ t.radTG p u w :=
  map_amplify A (t.T u) (t.T w) (t.radT p u w)

theorem Tape.radSG_amplify (p : Nat.Primes) (B : Box L) (u w : ℝ) :
    (t.amplify A).radSG p B u w = A.gen ◁ₐ t.radSG p B u w :=
  map_amplify A (t.S B u) (t.S B w) (t.radS p B u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
