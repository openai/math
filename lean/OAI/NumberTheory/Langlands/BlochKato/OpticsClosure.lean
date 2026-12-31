module

public import OAI.NumberTheory.Langlands.BlochKato.ReplicaAPI
import OAI.NumberTheory.Langlands.BlochKato.ReplicationClosure
import OAI.NumberTheory.Langlands.BlochKato.Eye.Lift
import OAI.Probability.Langlands.PointLift.PointLiftProof

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open Probability.Langlands

theorem repEyeAPI : RepEyeAPI := by
  exact @Eye.liftAPI replicaAPI flipAPI PointLift.api

end OAI.NumberTheory.Langlands.BlochKato
