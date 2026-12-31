module

public import OAI.NumberTheory.Langlands.EN.ReplicationAPI
import OAI.NumberTheory.Langlands.EN.RepGroup.RepCenter
import OAI.NumberTheory.Langlands.EN.RepApprox.RepSplit
import OAI.NumberTheory.Langlands.EN.RepCost
import OAI.NumberTheory.Langlands.EN.FlipsProof

/-! # Replication: closure file -/

namespace OAI.NumberTheory.Langlands.EN

public theorem replicationResults : ReplicationResults where
  repCenter_min := RepGroup.center_min
  split_of_repApprox := RepApprox.toSplit
  splitCost_of_repApprox := RepApprox.toSplitCost
  repFamily_of_flips := FlipsProof.flips_replication
  split_of_flips hf := by
    obtain ⟨_, rfl, _, h⟩ := FlipsProof.single_geo hf
    exact h.toSplit .gen trivial

end OAI.NumberTheory.Langlands.EN
