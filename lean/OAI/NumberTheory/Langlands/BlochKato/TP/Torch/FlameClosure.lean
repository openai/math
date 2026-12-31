module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.FlameAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Fires
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Ramp.RampProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.SceneClosure
import OAI.ArithmeticGeometry.Langlands.BranchClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Deck.BidClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.FeedClosure

/-! Closure node for the Torch flame. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

open ArithmeticGeometry.Langlands ArithmeticIntersections

attribute [local instance]
  sceneAPI screenAPI boxBranchAPI Toric.Deck.bidAPI
  Ramp.RampAPI.of_scene

theorem flameAPI : FlameAPI := by
  cases Mixed.Finish.feed
  exact fires

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
