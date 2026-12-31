module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Strip
public import OAI.NumberTheory.Langlands.Score.UnitLevels

/-!
# Specializing a layer-ramp at a scalar duration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable {R : Arith}

/-- A family of cuts in a bundle, indexed by the vertical coordinate on the
unit interval. Good ramps are decreasing with affine rank. -/
structure LayerRamp (X : R.Bundle) where
  mass : ℝ
  level : ℝ → X.Cut

namespace LayerRamp

variable {X : R.Bundle} (u : LayerRamp X)

structure Good : Prop where
  anti : AntitoneOn u.level (Set.Icc 0 1)
  affine : ∃ b : ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1,
    R.rank (u.level s).obj = u.mass + (s - 1/2)*b

def score [LengthComplete R.G] : Score X.Cut := .ofUnit u.level

def strips (v : R.Place) (t : ℝ) : Set (v.Lat X) :=
  (fun s => v.canSpec.strip 0 (s*t) X (u.level s)) '' Set.Ioc 0 1

open Classical in
/-- The cut in the window from 0 to t obtained by specializing each level
for duration s·t, then taking their supremum. -/
def win (v : R.Place) (t : ℝ) : Sb (v.reduce 0 t X.obj) :=
  if h : ∃ x, IsLUB (u.strips v t) (v.grow 0 t X x) then h.choose else ⊥

def lat (v : R.Place) (t : ℝ) : v.Lat X := v.grow 0 t X (u.win v t)

def pt [LMS.RevalueAPI.{0}] {v : R.Place} (e : v.Eval) (hx : 0 < X.rank) (t : ℝ) :
    e.system (X.row hx) := e.pt (u.lat v t)

end LayerRamp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
