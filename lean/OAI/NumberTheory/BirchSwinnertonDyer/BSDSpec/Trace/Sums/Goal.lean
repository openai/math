module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Varying
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Cut.Cutoffs

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

variable {d : ℕ → ℂ} {α r Z β : ℝ} {M : ℂ}

-- Keep both API lemmas with the same parameters as SeqGoal.
-- See Band.varying for the general version.
theorem Band.varies (h : Band d α r M Z β) :
    (hr : 0 ≤ r) → (hle : r ≤ α) → (hz : 0 ≤ Z) →
    (hb : 0 ≤ β) → (hmax : β ≤ maxBeta Z) → (hg : Growth d α) →
    Varies d α r M Z :=
  fun _ hle hz _ _ hg => h.varying hle hz hg

theorem Band.sharp (h : Band d α r M Z β)
    (hr : 0 ≤ r) (hle : r ≤ α) (hz : 0 ≤ Z)
    (hb : 0 ≤ β) (hmax : β ≤ maxBeta Z) (hg : Growth d α) :
    Sharp d α r M Z β := by
  exact Cut.sharp hr hle hz hb hmax hg h

theorem seqGoal : SeqGoal := by
  intro d α r M Z β hr hle hz hb hmax hg h
  exact ⟨h.varies hr hle hz hb hmax hg, h.sharp hr hle hz hb hmax hg⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
