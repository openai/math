module

public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
public import OAI.NumberTheory.Langlands.BlochKato.ReplicaDegreeAPI
public import OAI.NumberTheory.Langlands.BlochKato.FlipAPI
public import OAI.NumberTheory.Langlands.BlochKato.Whole
import OAI.NumberTheory.Langlands.BlochKato.SwapDescent
import OAI.NumberTheory.Langlands.BlochKato.FlipProof
import OAI.NumberTheory.Langlands.BlochKato.InteractionProof
import OAI.NumberTheory.Langlands.BlochKato.AugmentProof
import OAI.NumberTheory.Langlands.BlochKato.GradesProof

/-! # Closure for stabilization and replication

Paper 9 SW-R1/2. `replicaAPI` re-exported. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

theorem stabilizeAPI : StabilizeAPI := by
  exact stabilize_pf

attribute [local instance] replicaAPI

theorem flipAPI : FlipAPI := by
  exact FlipProof.api

theorem replicaInteractionAPI : ReplicaInteractionAPI := by
  exact interaction_pf

attribute [local instance] flipAPI replicaInteractionAPI

theorem replicaFamilyAPI : ReplicaFamilyAPI := by
  exact family_pf

attribute [local instance] replicaFamilyAPI

theorem replicaGradesAPI : ReplicaGradesAPI := by
  exact grades_pf

end OAI.NumberTheory.Langlands.BlochKato
