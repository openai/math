module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def

/-!
# Phase points with time
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan

set_option autoImplicit false

/-- A ray state and its time. In uses interpreted in future orientation.
Opposite-sheet states may be represented after negating spatial momenta. -/
abbrev Node := ℝ × Ray.Phase 3

namespace Node
variable (a : Node)

abbrev t : ℝ := a.1
abbrev z : Ray.Phase 3 := a.2
abbrev x : X 3 := a.z.1
abbrev p : X 3 := a.z.2

def pt : X 4 := Ray.event a.t a.z

/-- Frequency = Euclidean length of spatial covector. -/
def freq := Ray.freq a.z
def ok := 0 < a.freq
def dir : X 3 := a.freq⁻¹ • a.p
def lf : ℝ := Real.log a.freq

/-- Log-frequency chart. -/
def log : X 4 × X 3 × ℝ := (a.pt, a.dir, a.lf)
def gap (b : Node) : ℝ := dist a.log b.log

def mk (pt : X 4) (p : X 3) : Node := (pt 0, X.tail pt, p)
def dil (k : ℝ) : Node := (a.t, Ray.dil k a.z)

/-- Normalize to frequency one. -/
def unit : Node := a.dil a.freq⁻¹

end Node

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scan
