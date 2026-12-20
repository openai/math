module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineThm
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.MaxRank
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Triple
import OAI.NumberTheory.BSD.RADCOM.ST.PNT

/-!
# Provider of slot theory
-/

namespace OAI.NumberTheory.BSD.RADCOM

public theorem provideSlotTheory [C04.Engine.EngineThm.{1,0}] : SlotTheory where
  maxEval h := Sheet.Table.MaxRank.maxEval h logDensity_pWeight
  upgrade := C04.Overlap.upgrade
  pairOverlap := C04.Overlap.pairOverlap
  threeCollision := C04.Overlap.threeCollision

end OAI.NumberTheory.BSD.RADCOM
