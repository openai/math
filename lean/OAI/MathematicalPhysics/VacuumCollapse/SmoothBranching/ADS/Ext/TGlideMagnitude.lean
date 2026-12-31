module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideLoop

/-!
# Scales for the glider geometry

We work both on the Block zoom and in Scenario, where even the
worlds (indices for reading d and raw data) can be different.
Express the geometry in terms of `Magnitude` to cover both cases.
A `Magnitude` gives a family of scales (powers of d); all Kerr
parameters and meridian coordinates are defined in terms of those
scales. At `Magnitude.base`, see `T.Atlas`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage

namespace T

structure Magnitude [Zoom] where
  pow : ℝ → K

namespace Magnitude

def base [Zoom] : Magnitude := ⟨mon⟩

variable [Request] [Design] [Block] [Zoom] (m : Magnitude)

/-- Interpretation of `pow`, including a price with weight w
(use 1 on block, 0 in late scenario). This doesn't include smallness
against a specific set of constants. -/
structure Valid (w : ℝ) : Prop where
  weight : 0 ≤ w
  exactPrice (t : ℝ) : ExactPrice (w * t) (m.pow t)
  pos (t : ℝ) : 0 < m.pow t
  zero : m.pow 0 = 1
  add (t u : ℝ) : m.pow (t + u) = m.pow t * m.pow u
  anti : StrictAnti m.pow

abbrev h : K := m.pow hVal
abbrev ε : K := m.pow εVal
abbrev τ : K := m.pow τVal
abbrev s : K := m.pow sVal
abbrev D : K := m.pow DVal
abbrev r : K := m.pow rVal

def rad : K := 3 + m.s * K.real ridgeR
def spin : K := K.real (√3) * m.s / 2
def delta (r : K) : K := KerrK.delta m.spin r

def iso (r : K) : K := r - 1 + (m.delta r).sqrt

def amp (x : K) : K := m.iso m.rad * (x / m.rad).exp

def radius (x : K) : K := 1 + (m.amp x + (1 - m.spin ^ 2) / m.amp x) / 2
def distance (r : K) : K := m.rad * (m.iso r / m.iso m.rad).log

def mer (x : KV 2) : KV 2 := vec2 (m.radius (x 0)) (x 1 / m.rad)
def unmer (q : KV 2) : KV 2 := vec2 (m.distance (q 0)) (m.rad * q 1)

def scaleR (x : K) : K := (m.delta (m.radius x)).sqrt / m.rad
def merJac (x : KV 2) : KMat 2 2 := Matrix.diagonal (vec2 (m.scaleR (x 0)) m.rad⁻¹)

end Magnitude
end T

namespace Stage.Scenario

def mag [Request] [Design] [Forecast] [Block] [Script] [Zoom] [Desk] [Desk.Compact] [Scenario] :
    T.Magnitude :=
  ⟨fun t => K.of ((@Block.scale _ _ _ world)^t)⟩

end Stage.Scenario

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
