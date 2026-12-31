module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.JetMover
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMover

/-!
# Jet followed by realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open Arith

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]

variable (m : PrimeMotion P G) (close : Bool) (l : t.Label G) (w : ℝ) (g : Profile G)

local notation "S" => m.D.sub.stage close

/-- Jet on grade zero to `g`, followed by realization. -/
abbrev atSlot : AddMap (m.horiz close).R R :=
  ((S).jet S l m.sample w 0 g).seq (S).realize.toAddMap

/-- Spectator comparison. -/
def slotMover : (m.atSlot close l w g).Mover (m.horiz close).F R.nInclT :=
  ((S).jetMover S l m.sample w 0 g).seq (S).realize.mover

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
