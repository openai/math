module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.AxisCopies
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Badge

/-!
# Repeating unit rectangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open scoped Pointwise

namespace Cut

theorem tensor_assoc_unit {S : PP Mat} {X U Y : Cut S} {s t : Set Key}
    (u : U ≤ unit) (x : X.In s) (y : Y.In t) (d : DirectKeys s t) :
    (X ⊗ᵤ U) ⊗ᵤ Y = X ⊗ᵤ (U ⊗ᵤ Y) := by
  have v : U.In {0} := fun _ h => in_unit (u h)
  refine tensor_assoc_of x v y ?_ ?_ ?_ ?_
  · simp [DirectKeys,Set.InjOn]
  · simpa using d
  · apply DirectKeys.symm
    simp [DirectKeys,Set.InjOn]
  · simpa using d

end Cut

namespace Ivl

variable {S : Space} {K : Finset Key} {I : Ivl S} {X : Cut S}

theorem badge_axis_copies {p : S.pred Mat.one} {s : Set Key}
    (x : X.In s) (d : DirectKeys s K) :
    I.badge X (.place (.single 0) p) ⊗ᵤ Cut.axis K =
      I.rect (Cut.axis K).ivl X (Cut.copies K p) := by
  have u : Cut.place (.single 0) p ≤ Cut.unit := Cut.place_le_place.mpr le_top
  rw [badge, Cut.sup_tensor_axis, Cut.tensor_assoc_unit u x (Cut.le_axis.mp le_rfl) d,
    Cut.tensor_axis_place]
  simp [rect, tensor_lo]

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
