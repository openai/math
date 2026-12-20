module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceDeformation.Projection
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
public import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.BertiniSpec

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD


namespace Deformation

open Plane

variable {k : Type} [Field k] [IsAlgClosed k] [PicCore.Bertini]

theorem IsCover.integral_D {d : ℕ} {X : Scheme} [IsIntegral X]
    {p : X ⟶ Plane (Sp k)} (h : IsCover d p) (two : 2 ≤ d)
    (sm : Smooth (p ≫ π (Sp k))) (sd : Smooth ((flag p).ι 1 ≫ p ≫ π (Sp k))) :
    IsIntegral ((flag p).D 1) := by
  have := h.proper
  have := h.projective
  have := (Scheme.Hom.geometricallyConnected_iff_of_algClosed
    (p ≫ π (Sp k))).mpr inferInstance
  have hyp : ((flag p).ι 1).IsHypersurface (flag p).x := by
    simpa only [pow_one] using (flag p).reg_x.thick 1
  have conn := PicCore.Bertini.connected (p ≫ π _) (h.dim_two (by omega)).ge h.ample
    (flag p).reg_x (h.over two).x_regular hyp
  have := (Scheme.Hom.geometricallyConnected_iff_of_algClosed _).mp conn
  exact Scheme.Hom.isIntegral_of_smooth ((flag p).ι 1 ≫ p ≫ π (Sp k))

end Deformation
end OAI.AlgebraicGeometry.FunctionFieldBSD
