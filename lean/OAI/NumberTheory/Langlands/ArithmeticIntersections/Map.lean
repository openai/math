module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.ReduceMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# Transporting a tape across a strong map (data)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {R S : Arith} {P : PrimePlaces R} {L : ℝ}

@[instance_reducible]
def TapeSource.map (t : TapeSource R) (m : Arith.Map R S) : TapeSource S where
  T w := m.bundle (t.T w)
  mult := t.mult

/-- Transport the tape by an extension. Use when the places match. -/
@[instance_reducible]
def Tape.map (t : Tape P L) (m : Arith.Map R S) (Q : PrimePlaces S) : Tape Q L where
  toTapeSource := t.toTapeSource.map m
  uses := t.uses
  S B w := m.bundle (t.S B w)
  ev B w := m.c.map (t.ev B w)
  res B C w := m.c.map (t.res B C w)
  radT p u w := m.c.map (t.radT p u w)
  radS p B u w := m.c.map (t.radS p B u w)
  cross p B C w a b :=
    m.reduceInv (P.place p) (Q.place p) a b _ ≫ₐ
    m.c.map (t.cross p B C w a b) ≫ₐ
    m.reduceHom (P.place p) (Q.place p) a b _

variable (t : Tape P L) (m : Arith.Map R S) (Q : PrimePlaces S)

theorem Tape.evG_map (B : Box L) (w : ℝ) :
    (t.map m Q).evG B w = m.g.map (t.evG B w) :=
  m.bundle_map (t.T w) (t.S B w) (t.ev B w)

theorem Tape.resG_map (B C : Box L) (w : ℝ) :
    (t.map m Q).resG B C w = m.g.map (t.resG B C w) :=
  m.bundle_map (t.S B w) (t.S C w) (t.res B C w)

theorem Tape.radTG_map (p : Nat.Primes) (u w : ℝ) :
    (t.map m Q).radTG p u w = m.g.map (t.radTG p u w) :=
  m.bundle_map (t.T u) (t.T w) (t.radT p u w)

theorem Tape.radSG_map (p : Nat.Primes) (B : Box L) (u w : ℝ) :
    (t.map m Q).radSG p B u w = m.g.map (t.radSG p B u w) :=
  m.bundle_map (t.S B u) (t.S B w) (t.radS p B u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
