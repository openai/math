module

public import OAI.AlgebraicTopology.OpenCell.Recognition
public import OAI.AlgebraicTopology.Compactification.Puncture

namespace OAI

@[expose] public section
namespace AlgebraicTopology.OpenCell
open Set _root_.Topology Filter Metric
open AlgebraicTopology.Compactification.Stereographic
/-- For a compact Hausdorff second countable `X` with `x : X`,
the deep classification input is reducible to showing every compact in `away x` lies in the
range of some open `ℝ^4` chart of `away x`. No compatibility between those charts is needed. -/
theorem punct_engulf_iff {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] (x : X) :
    Nonempty (X ≃ₜ S4) ↔
      ∀ K : Set (away x), IsCompact K → ∃ f : EuclideanSpace ℝ (Fin 4) → away x,
        IsOpenEmbedding f ∧ K ⊆ range f := by
  rw [punct_iff x]
  constructor
  · rintro ⟨F⟩ K _
    exact ⟨F.symm, F.symm.isOpenEmbedding, F.symm.surjective.range_eq ▸ subset_univ _⟩
  · intro h
    let : LocallyCompactSpace (away x) := (isOpen_compl_singleton (x := x)).locallyCompactSpace
    exact homeomorphic_of_compact_engulfing h
end AlgebraicTopology.OpenCell

end

end OAI
