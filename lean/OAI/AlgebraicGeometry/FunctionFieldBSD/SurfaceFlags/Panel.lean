module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Spec
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

instance projective : IsProjective P.π := P.surface.projective

instance integral : IsIntegral P.X := P.surface.integral

instance proper : IsProper P.π := P.projective.isProper

instance sft : IsSFT P.π := {}

instance noetherian : IsNoetherian P.X := by
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  exact {}

abbrev sch : SchFT k where
  X := P.X
  π := P.π

theorem integral_D : IsIntegral (P.D 1) := P.surface.integral_D

abbrev schD (m : ℕ) : SchFT k where
  X := P.D m
  π := P.ι m ≫ P.π
  sft := {}

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
