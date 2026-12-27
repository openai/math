module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Operations
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.TF.TFKind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Extend

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat

variable {P K L : Type} [Field K] [NormedField L]

/-- Extend along a dense range, given compatible log valuation on scalars -/
theorem TF.extend_dense (F : TF P K) (f : K →+* L) (hd : DenseRange f)
    (t : ℝ) (ht : 0 < t) (h : ∀ x, x ≠ 0 → F.logVal x = ↑(Real.log ‖f x‖ / t)) :
    ∃ G : TF P L, G.pullCoeff f = F ∧ G.AtTemp t := by
  exact (WeakLift.dense hd).temp F t ht h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat
