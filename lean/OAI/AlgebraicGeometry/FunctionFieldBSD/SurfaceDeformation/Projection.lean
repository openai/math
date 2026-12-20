module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Plane
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Cover
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
public import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Plane

variable {d : ℕ} {S T X Y : Scheme.{0}} {k : Type} [Field k]

namespace IsCover

variable {p : X ⟶ Plane S} (h : IsCover d p)
include h

theorem side : IsCover d (Plane.side p) := h.pull (sq_line p)

theorem corner (b) : IsCover d ((flag p).κι b 1 1 ≫ (flag p).ι 1 ≫ p ≫ π S) :=
  h.pull (sq_corner p b)

theorem proper : IsProper (p ≫ π S) := by have := h.finite; infer_instance

theorem over (hd : 2 ≤ d) : (flag p).Over (p ≫ π S) d := by
  have := h.proper
  have := h.flat
  exact {
    two_le := hd
    flat := inferInstance
    qc := inferInstance
    lft := inferInstance
    sep := inferInstance
    x_regular := (flag_coords p).regular_of_flat none
    finite_onLine := h.side.finite
    flat_onLine := h.side.flat
    rank_onLine := h.side.rank }

theorem ample [IsAffine S] : (flag p).H.IsAmple := by
  have := h.finite
  have := QuasiCompact.compactSpace_of_compactSpace (π S)
  have hv := (PSpace.isVeryAmple_relO1 Axis S).isAmple
  exact (hv.of_isomorphic (iso_H S)).pull_affine p

theorem projective [IsAffine S] : IsProjective (p ≫ π S) :=
  (isProjective_iff_exists_isAmple _).mpr ⟨h.proper, _, h.ample⟩

end IsCover

variable (k)

theorem Plane.dim : Order.krullDim (Plane (Sp k)) = 2 := by
  rw [← Scheme.topologicalKrullDim_eq, PSpace.dim, card_axis]
  norm_num

theorem Plane.dim_side : Order.krullDim (SideLine (Sp k)) = 1 := by
  rw [← Scheme.topologicalKrullDim_eq, PSpace.dim, card_side]
  norm_num

variable {k} {p : X ⟶ Plane (Sp k)}

theorem IsCover.dim_two (h : IsCover d p) (pos : 0 < d) : Order.krullDim X = 2 :=
  (h.dim pos).trans (Plane.dim k)

theorem IsCover.dim_D (h : IsCover d p) (pos : 0 < d) :
    Order.krullDim ((flag p).D 1) = 1 :=
  (h.side.dim pos).trans (Plane.dim_side k)

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
