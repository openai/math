module
public import OAI.NumberTheory.EllipticRank.Statement
public import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.RankCircuits.Analytic.HW.Radial

namespace OAI.NumberTheory.EllipticRank

open OAI.NumberTheory.RankCircuits

/-- To prove the Upper statement it suffices to obtain the OAI.NumberTheory.RankCircuits
arithmetic conclusions including the existence statement (without assumptions). -/
public theorem upper_of_arithmetic (hex : CompletionExistence) (har : Arithmetic) : Upper := by
  intro E hE
  constructor
  · obtain ⟨L, _, hL⟩ := hex E hE
    exact ⟨L, hL.1, fun _ h => OAI.NumberTheory.RankCircuits.HW.IsLFunction.unique h hL.1⟩
  intro L hL
  obtain ⟨hb, _, hr⟩ := har E hE
  exact ⟨fun _ hs => hr.nonzero (OAI.NumberTheory.RankCircuits.HW.IsLFunction.continued hL) (by linarith), hb L hL⟩

end OAI.NumberTheory.EllipticRank
