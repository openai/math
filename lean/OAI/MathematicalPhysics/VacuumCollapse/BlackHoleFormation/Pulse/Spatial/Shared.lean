module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A dual-AP treatment of the spatial ends

Each of the two wedges has coordinates (t,x,q) where (v,w)=(exp t,x/exp t) are
its AP coordinates, q the lifted angle. In the future wedge we reverse time before AP;
thus v_f ≈ −retarded time after shift. We use the evolution from x=1 down to x=0+ there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP

inductive Wing
| past
| future
deriving DecidableEq

/-- t-weight κ/16 in the estimate for rescaled curvature remainder. -/
def Wing.κ : Wing → ℕ
| .past => 30
| .future => 29

/-- t-weight h/16 for rescaled connection. -/
def Wing.h : Wing → ℕ
| .past => 15
| .future => 14

/-- x-weight in the curvature energy. -/
def Wing.a : Wing → ℝ
| .past => 0
| .future => 3/2

def Wing.base : Wing → ℝ
| .past => 0
| .future => 1

abbrev Pt := (ℝ × ℝ) × AP.Q
abbrev Pt.t (p : Pt) := p.1.1
abbrev Pt.x (p : Pt) := p.1.2
abbrev Pt.q (p : Pt) := p.2

/-- Convert cylindrical point to AP, time offset already removed. -/
def Pt.ap (p : Pt) : AP.Pt :=
  ((Real.exp p.t, p.x * Real.exp (-p.t)), p.q)

def σ (t : ℝ) : ℝ := Real.exp (-t / 16)

/-- Truncation of a cylindrical wedge. -/
structure Box where
  /-- left edge -/
  lo : ℝ
  /-- right edge at base -/
  hi : ℝ
  /-- final x -/
  stop : ℝ

def Wing.offset : Wing → ℝ → ℝ
| .past, _ => 0
| .future, x => 10 * Real.log x

def Box.Ok (w : Wing) (b : Box) : Prop :=
  (0 < b.stop) ∧ (w = .past → b.stop ≤ 7/5) ∧ (w = .future → b.stop < 1) ∧
  b.lo + 1 ≤ b.hi + w.offset b.stop

def Box.right (w : Wing) (b : Box) (x : ℝ) := b.hi + w.offset x

def Box.Within (w : Wing) (b : Box) (p : Pt) : Prop :=
  p.x ∈ Set.uIcc w.base b.stop ∧ p.t ∈ Set.Icc b.lo (b.right w p.x) ∧ p.q ≠ 0

/-- Points with normalized q up to fixed factors. -/
def Pt.Regular (p : Pt) : Prop := ‖p.q‖ ∈ Set.Icc ((1 : ℝ)/2) 2

/-- Freeze the x variable to evaluate tangential jets. -/
def Pt.freeze (p : Pt) (z : Pt) : Pt := ((z.t,p.x),z.q)

/-- Zoom in x. Evaluate conormal jets at p=xz (depth zoom factor equal to base depth). -/
def Pt.zoom (p : Pt) (z : Pt) : Pt := ((z.t,p.x * (1 + z.x - p.x)),z.q)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
