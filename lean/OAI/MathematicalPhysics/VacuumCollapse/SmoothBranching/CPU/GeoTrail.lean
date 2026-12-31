module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API

/-!
# Microlocal beams and ray tracks

Primitives for Ch–k, Vd.

A beam is a spacetime phase-space sample (full covector, *not*
projectivized). The gap between beams ignores the size and unoriented
sign of their covectors (as in Cj). We also use relative errors measured
at a given frequency, when sign and size matter.

We represent strings by an interpolation through all intermediate times:
a track is a raw function of slice time with values in spatial phase space.
A valid string remains in the chamber and has small *relative* errors
against exact flow on each bounded subinterval (continuous-time version
of Ch3).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

noncomputable section

open Bichar

/-- Point and spacetime covector. -/
@[ext]
structure Beam where
  x : V 4
  k : V 4
  deriving Inhabited

def Beam.time (b : Beam) : ℝ := b.x 0

def Beam.freq (b : Beam) : ℝ := ‖b.k‖

def Beam.neg (b : Beam) : Beam := ⟨b.x, -b.k⟩

/-- Distance between unoriented directions. -/
def axisErr (k q : V 4) : ℝ :=
  min ‖‖k‖⁻¹ • k - ‖q‖⁻¹ • q‖ ‖‖k‖⁻¹ • k + ‖q‖⁻¹ • q‖

def Beam.gap (a b : Beam) : ℝ := ‖a.x - b.x‖ + axisErr a.k b.k

/-- Error between beams at frequency `k`, including covector
(relative to `k`, with sign). -/
def Beam.diff (a b : Beam) (k : ℝ) : ℝ := ‖a.x - b.x‖ + ‖a.k - b.k‖ / k

/-- Relative phase-space error at frequency `k`. -/
def phaseErr (k : ℝ) (e f : Phase) : ℝ := ‖e.1 - f.1‖ + ‖e.2 - f.2‖ / k

/-- Positive-branch beam. -/
def onRay (g : Met) (t : ℝ) (e : Phase) : Beam :=
  ⟨tx t e.1, cov g t e⟩

/-- Spacetime track in spatial phase space. Usually a segment of it
is an approximate bicharacteristic. -/
abbrev Track := ℝ → Phase

namespace Track

def x (f : Track) (t : ℝ) : V 4 := tx t (f t).1

def beam (f : Track) (g : Met) (t : ℝ) : Beam := onRay g t (f t)

def freq (f : Track) (t : ℝ) : ℝ := ‖(f t).2‖

def dir (f : Track) (t : ℝ) : Phase := normed (f t)

/-- Chamber condition at time `t`. -/
def Ok (f : Track) (t : ℝ) : Prop :=
  (f t).2 ≠ 0 ∧ rad (f t).1 ≤ 0.13265

/-- Kick over one step (use for bounded steps). -/
def err (f : Track) (g : Met) (s t : ℝ) : ℝ :=
  phaseErr (f.freq s) (ray g s (f s) t) (f t)

end Track

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
