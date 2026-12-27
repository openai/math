module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.SchurGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Global
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Centered

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

open BSD

theorem theoremAt {K : Type} [Field K] [NumberField K] [Places K]
    {ι : Type} [Finite ι] (A : ι → Points K) (h : ∀ i, (A i).IsAV)
    (r : Recipe ι) (d : ℕ) :
    TheoremAt (standard K) A r d := by
  exact theoremAt_of_twisted A h r d (fun _ _ _ _ p => p.twisted)

theorem goal : Goal canonical := by
  refine ⟨?_, ?_⟩
  · exact log_proof
  · intro K _ _ ι _ A
    let := choices K
    exact theoremAt A

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
