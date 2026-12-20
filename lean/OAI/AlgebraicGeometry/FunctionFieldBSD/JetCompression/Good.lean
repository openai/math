module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Fit
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PowFlat

/-!
# The goodness condition

This file defines the condition used to prove the interpolation estimate
for thick curves. On reduced curves the condition is Fit.

-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence


namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

variable {k : Type} [Field k] {d m : ℕ} (P : Panel k d)

/-- A module is Good if all its layers are exact repeats of the first,
which is Fit. -/
structure Good (hm : 0 < m) (c : ℤ) (r : ℕ) (M : (P.D m).Mod) : Prop where
  flat : M.PowFlat ((P.ι m).rawMap P.F.x) m
  fit : P.Fit c r (M.pb (P.X.thickIncl P.F.x hm))

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
