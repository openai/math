module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutLift

/-!
# Untyped array core

Core declarations (`PP` and `RankPP` level) for untyped arrays.
This file adds graphs of matrix maps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut

variable {S : PP Mat} {a b : Mat}

/-- Graph of a matrix on the specified frames. -/
def graph (e : Frame a) (f : Frame b) (u : Mor a b) : Cut S :=
  place (e.pair f) (S.graph u)

/-- Coordinate embedding from unit. -/
def axTo (k : Key) : Cut S :=
  graph (.single 0) (.single k) (aid _)

/-- Coordinate projection from coordinate block (totalized). -/
def axFrom (K : Finset Key) (k : Key) : Cut S :=
  graph (.keys K) (.single 0) ((Frame.keys K).change (.single k))

/-- Move from unit to the given coordinate. -/
def put (k : Key) (X : Cut S) : Cut S := (axTo k).image X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut
