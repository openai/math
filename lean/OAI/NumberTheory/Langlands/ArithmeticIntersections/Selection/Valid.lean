module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeRun
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun

/-!
# Script requirement for runs and tapes

Specialization is in the arithmetic metric system. Go
to evaluations to check the script measurements; in particular
different sectors are read at their respective evaluations.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith Meters

variable {K : LabelKit} {B : Base} [HaveSun] [Full B.R] {T : Script K}

namespace Run
variable {F : Regs K.groupoid B.R} (P : Run B T F)

def casting (p : Nat.Primes) : Casting T p (B.prime p).system F.toSGFun where
  anchor A r := (B.prime p).canSun (P.line A r)
  sample := P.sample
  shot i h := (B.prime p).canSun (dilate h.val (P.shot i))

def castEval {p} (ω : (B.prime p).Eval) : Casting T p ω.system F.toSGFun :=
  (P.casting p).map fun _ x => (B.prime p).sections.rep x ω

def Correct (E : Set Nat.Primes) (r : Lab K → ℝ) (k : PosReal) : Prop :=
  ∀ ⦃p⦄, p ∈ E → ∀ ω, (P.castEval (p := p) ω).Correct (B.sectors ω) r k

end Run

/-- Validity of a tape, under `S.Valid`. -/
structure Tape.Valid {o : Loom K} {S : Stage B o} (P : Tape S T) (E : Set Nat.Primes) :
    Prop extends P.Fired E where
  correct (t) : (P.run t).Correct E o.rate t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

