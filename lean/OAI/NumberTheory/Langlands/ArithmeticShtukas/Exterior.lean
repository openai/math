module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Spine
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Workshop.Prize
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NonvanishingAndInterpolation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RankOne
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vectors
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.Satake.LawClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Picard
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure

/-! Closure for exterior seam. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open RepresentationTheory.Langlands

attribute [local instance]
  cuspDecay haveAutoApprox hasFiniteVolume haveCuspRealization
  hasFlath Satake.law

public theorem haveVectors' : HaveVectors := by
  exact haveVectors

attribute [local instance] haveVectors'

namespace Workshop

variable [_root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers] {w : Workshop}

public theorem Initiated.prize (h : w.Initiated) : w.Prize := by
  intro B _ T _
  have := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.haveSC
  have hh : (w.construction T).Ready := h T
  have ht : (w.construction T).Works := hh.works
  have hf : (w.construction T).WorksForCusps := ht.forCusps
  exact @hf

public theorem Prize.spine (h : w.Prize) : Spine := by
  have := _root_.OAI.NumberTheory.Langlands.FundamentalCurve.havePicard
  constructor
  intro B _ T _
  have ht : (w.construction T).WorksForCusps := h T
  exact solutions_of_parts (rankOne _) ht.higherRank centering

end Workshop
end OAI.NumberTheory.Langlands.ArithmeticShtukas
