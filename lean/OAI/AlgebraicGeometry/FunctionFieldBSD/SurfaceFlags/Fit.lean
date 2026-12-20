module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Point
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

namespace Panel

variable {k : Type} [Field k] {d : ℕ} (P : Panel k d)

/--
A module on the integral curve is Fit with allowance c and rank r if
* coherent
* Euler characteristic ≤ c·r·d
* twists ≥ c are acyclic
* free rank r at the marks

This slot condition makes sense on singular projected curves (with
non-singular marks enforced by our splitting condition).
-/
structure Fit (c : ℤ) (r : ℕ) (M : (P.D 1).Mod) : Prop where
  fp : M.FP
  euler_le : M.euler (P.ι 1 ≫ P.π) ≤ c * r * d
  regular : M.Regular (P.HD 1) c
  basis (b : BFlag.Mark d) :
    let p := P.pointD zero_lt_one b
    Nonempty (Module.Basis (Fin r) ((P.D 1).Os p) (M p))

end Panel
end OAI.AlgebraicGeometry.FunctionFieldBSD
