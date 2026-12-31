module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.AbelLength

/-! # Strictness at a rank reading -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace Bundle

variable {R : Arith} (A B : R.Bundle) (a : R.C → ℝ) (f : Mor A.gen B.gen)

/-- Rank of the obstruction to strictness. -/
def obsDefect : ℝ := a (A.domain B f).quot

/-- Strictness (Definition fc:stack:strict when a is a point).
Equivalently, the graph projects isomorphically onto the source in a
watch realizing the reading. -/
structure StrictAt : Prop where
  rat : A.Rat B f
  eq : A.obsDefect B a f = 0

/-- Specialized rank at a reading, for strict arrows. -/
def obsRank : ℝ := a B.obj - a (A.im B f).quot

end Bundle

/-- Right exact observation functor. -/
structure Watch (R : Arith) where
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  F : AF R.C D
  scale : ℝ
  rank_bundle (X : R.C) [IsBundle X] : len D (F X) = scale * R.rk X
  rightExact : F.RightExact

attribute [instance] Watch.abel Watch.measured

namespace Watch

variable {R : Arith} (w : Watch R) (A B : R.Bundle) (f : Mor A.gen B.gen)

def read (X : R.C) : ℝ := len w.D (w.F X)

open scoped Ac

open Classical in
/-- Specialized arrow, when strict. -/
def sp : Mor (w.F A.obj) (w.F B.obj) :=
  if h : (w.F.map (A.src B f)).IsIso then h.iso.inv ≫ₐ w.F.map (A.tgt B f) else 0
