module

public import OAI.NumberTheory.Transcendence.Geo.Scheme.Radicial
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

variable {S T X Y : Scheme.{0}}

/-- Finite flat of specified degree. -/
structure IsCover (d : ℕ) (p : X ⟶ S) : Prop where
  finite : IsFinite p
  flat : Flat p
  rank (s) : p.finrank s = d

namespace IsCover

variable {d : ℕ} {p : X ⟶ S}

theorem pull {p' : Y ⟶ T} {f : Y ⟶ X} {g : T ⟶ S}
    (h : IsCover d p) (sq : IsPullback f p' p g) : IsCover d p' where
  finite := MorphismProperty.of_isPullback (P := @IsFinite) sq h.finite
  flat := MorphismProperty.of_isPullback (P := @Flat) sq h.flat
  rank t := by
    have := h.flat
    have := h.finite
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ sq]
    exact h.rank _

theorem surjective (h : IsCover d p) (pos : 0 < d) : Surjective p := by
  have := h.flat
  have := h.finite
  exact p.one_le_finrank_iff_surjective.mp fun s => by rw [h.rank]; exact pos

theorem dim (h : IsCover d p) (pos : 0 < d) : Order.krullDim X = Order.krullDim S := by
  have := h.flat
  have := h.finite
  have := h.surjective pos
  rw [Order.krullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_coheight,
    ← p.surjective.iSup_comp]
  simp only [p.coheight_of_flat_locallyQuasiFinite]

end IsCover
end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
