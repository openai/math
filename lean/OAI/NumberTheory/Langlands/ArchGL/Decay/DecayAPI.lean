module

public import OAI.NumberTheory.Langlands.ArchGLDefs
public import OAI.NumberTheory.Langlands.Arch.Crude
public import OAI.NumberTheory.Langlands.Blocks.ParInd

/-!
# Decay for tempered representations: interface
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArchGL

/-- Whittaker decay for tempered reps and shifted inductions thereof. -/
class Decay : Prop where
  tempered {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {π : HilbRep (MGL n K)} :
    π.ArchTempered → Arch.WhDecay 0 π
  shifted {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
      (π : ∀ i, HilbRep (MGL (s.size i) K)) (t : ι → ℂ)
      (h : ∀ i, (π i).ArchTempered)
      {b : ℝ} (hb : 0 ≤ b) (ht : ∀ i, |(t i).re| ≤ b) :
    Arch.WhDecay b (s.parInd fun i => (π i).detTwist (LocalChar.normPow K (t i)))

end OAI.NumberTheory.Langlands.ArchGL
