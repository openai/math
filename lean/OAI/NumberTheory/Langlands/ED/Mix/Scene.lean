module

public import OAI.NumberTheory.Langlands.ED.Mix.WindowCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Field test in ambient coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith
open scoped Ac

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

structure Scene (s : Sample P G) where
  C : R.Bundle
  E : R.Bundle
  Y : R.Bundle
  x : C.Cut
  a : (C.tensor E).Cut
  b : (E.tensor Y).Cut
  xc : s.Core C x
  ac : s.Core (C.tensor E) a

namespace Scene

open CategoryTheory.Langlands

variable (D : Scene s)

def deck := (D.C.tensor D.E).tensor D.Y

section
variable (z : TimeGroup G)

def low : D.deck.Cut := fringe (s.act D.C z D.x) _ _

def high : D.deck.Cut :=
  crosscut (s.act D.C z D.x) (s.act (D.C.tensor D.E) z D.a) D.b
end

variable (l w g)
local notation "S" => l.slots.slot w g

def raw := ((D.C.tensor S).tensor D.E).tensor D.Y

def left : (D.C.tensor S).Cut :=
  l.seedJet s w g D.C D.x

def both : ((D.C.tensor D.E).tensor S).Cut :=
  l.seedJet s w g (D.C.tensor D.E) D.a

def rawLow : (D.raw l w g).Cut :=
  fringe (D.left l w g) _ _

def rawHigh : (D.raw l w g).Cut :=
  crosscut (D.left l w g) ((tSwapRight ..).hom.push (D.both l w g)) D.b

end Scene

end OAI.NumberTheory.Langlands.ED.Mix
