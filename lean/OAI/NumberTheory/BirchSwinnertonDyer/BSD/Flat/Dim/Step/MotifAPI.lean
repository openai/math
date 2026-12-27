module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Motif.Motif
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.MotifImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

/-- The two orientation gadgets for catalytic layers. Their specification is `Motif.Frame.Ready`. -/
public theorem Step.motif {k : ℕ} (h : Step k) {θ : ℝ} (hθ : 0 < θ) :
    ∃ F : Motif.Frame k, F.Ready θ := by
  exact MotifImpl.ready h hθ

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
