module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Path

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {k : Type} [Field k] {d : ℕ}

structure DeformationData (U : Panel k d) where
  A : Panel k d
  ν : U.X ⟶ A.X
  ν_π : ν ≫ A.π = U.π
  flag : A.F.pull ν = U.F
  stalk (b : BFlag.Mark d) : Function.Bijective (ν.mapOs (U.point b))
  S : Panel k d
  path : S.Path
  path_smooth : SmoothOfRelativeDimension 2 path.π
  smooth : Smooth S.π
  smooth_D : Smooth (S.ι 1 ≫ S.π)
  rank : ℕ
  line : Fin rank → S.X.Line
  trivial (i) : (S.ι 1).lineMap (line i) = 1
  scalar : ℕ
  pos : 0 < scalar
  cost : ℕ

end OAI.AlgebraicGeometry.FunctionFieldBSD
