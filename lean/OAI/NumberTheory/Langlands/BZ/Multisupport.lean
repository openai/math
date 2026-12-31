module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.Blocks.Volume
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Support recognition via multilinear form (lower parabolic)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

class Multisupport (K : Type) [NontriviallyNormedField K] : Prop where
  support_of_lower [LocalFld K] [IsUltrametricDist K]
      {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
      (s : Blocks n ι) {π : SmRep (MGL n K)}
      (τ : ∀ i, SmRep (MGL (s.size i) K))
      (hπ : π.Irred) (hτ : ∀ i, (τ i).Irred)
      (B : π →ₗ[ℂ] MultilinearMap ℂ (fun i => (τ i).V) ℂ) (hne : B ≠ 0)
      (hu : ∀ u ∈ s.lowerUnipotent K, ∀ v w, B (π.ρ u v) w = B v w)
      (hd : ∀ d v w, B (π.ρ (s.block d) v) (fun i => (τ i).ρ (d i) (w i)) =
          (Real.sqrt (s.delta d) : ℂ)⁻¹ * B v w) :
    (Irr.ofRep π).support = ∑ i, (Irr.ofRep (τ i)).dual.support

abbrev AllMultisupport : Prop := ∀ (K : Type) [NontriviallyNormedField K], Multisupport K

export Multisupport (support_of_lower)

end OAI.NumberTheory.Langlands.BZ
