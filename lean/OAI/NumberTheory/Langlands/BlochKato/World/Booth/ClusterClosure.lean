module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.ClusterAPI
import OAI.NumberTheory.Langlands.BlochKato.Weave.Rain
import OAI.NumberTheory.Langlands.LMS.JClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PricingClosure

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections

public theorem World.Booth.clusterAPI : World.Booth.ClusterAPI := by
  have := Packet.stabilization
  have := LMS.jTheory.{0}
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sp
  exact Weave.cluster sp


end OAI.NumberTheory.Langlands.BlochKato
