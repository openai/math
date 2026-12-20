module

public import OAI.NumberTheory.BSD.RADCOM.C05.Geom.StackFlag

/-!
# Sector masks and grading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

open scoped Classical

variable {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)

/-- Direct sum over a subset. -/
def mask (A : Set ι) : C.Cut :=
  s.box fun i => if i ∈ A then (s.part i).full else ⊥

variable [LinearOrder ι]

/-- Graded pieces on summands. -/
def gradeCut (U : C.Cut) (i : ι) : C.Cut :=
  (s.pr i).map (U ⊓ s.mask (Set.Iic i))

def gradedCut (U : C.Cut) : C.Cut := s.box (s.gradeCut U)

variable [C.Length] [C.Complete]

/-- Grade a flag; one result per summand. -/
def gradeFlag (x : s.total.Flag) (i : ι) : (s.part i).Flag :=
  (s.part i).ofCuts fun t => s.gradeCut (x.atCut t) i

/-- Graded flags recombined on the original object. -/
def gradedFlag (x : s.total.Flag) : s.total.Flag := s.boxFlag (s.gradeFlag x)

end OAI.NumberTheory.BSD.RADCOM.Sheet.Stack
