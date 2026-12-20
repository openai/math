module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.SurfaceFlags.Tilt
public import OAI.AlgebraicGeometry.FunctionFieldBSD.UniformRankGap.EvalComplete
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Bound
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
public import OAI.NumberTheory.Transcendence.Geo.ModSh.VB
public import Mathlib.Basic.Real.Basic

/-!
# Positive-density vacuum

We arrange the outer push so that the vacuum bundle on X is bounded, its
normalized h⁰ uniformly positive, H¹ vanishes, and all linear maps on
sections to a chosen scalar twist are realized.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Board

variable {k : Type} [Field k] {d q : ℕ} (B : Board k d q)

/-- Outer vacuum on X: push after twisting. -/
abbrev pool {R : ℕ} (U : B.Tilt R) (w : ℕ) : B.X.Mod :=
  (B.F.H ^ w).toMod.fwd U.hom

structure Reservoir (b : ℤ) (T : ℕ) (ρ : ℝ) (E : B.X.Mod) : Prop where
  bound : E.HasBound B.F.H b
  van : Subsingleton (E.H 1)
  more : Subsingleton ((E.twist (B.F.H ^ (3*T))).H 1)
  eval : E.EvalComplete (B.F.H ^ T).toMod B.π
  density : ∃ r, E.VBOfRank r ∧ ρ * (r : ℝ) ≤ E.h B.π 0

end OAI.AlgebraicGeometry.FunctionFieldBSD.Board
