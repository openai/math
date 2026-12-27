module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.HEmbedding
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Theory
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.StableDef
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Stab.Watch

/-!
# Spectator stabilization theorem
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT

variable {P : Places} {G : Rig}

/-- Embedding in a system stable under cylindrical extension, preserving
every generic law obeyed in the input. The rig can grow. -/
theorem stabilize (S : HSystem P G) :
    ∃ (H : Rig) (T : HSystem P H), Stable T ∧
      (∀ L, S.gen.Obeys L → T.gen.Obeys L) ∧
      Nonempty (S.Embedding T 1) := by
  exact Stab.stabilize_impl S

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
