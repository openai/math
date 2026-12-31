module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoCanopy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic

/-!
# Portal to the screen solver

Operators used outside the matching construction (ADS qscreen, qpre).
Each operator takes only sparse configuration data such as the strip,
not a whole localization plan.

* `regular` is the reference regular filling with gauge tidied at the
  center.
* `grow` instead fills with a small body/screen and optionally
  activates the controls.
* `reading` is the response in the control channels, i.e., the
  observable used as control potential.
* `wallJ` is the mass correction to the drive.

The control input is a test function of time for second and fourth
order electric readings, in a calibrated clock and axial frame.
Use zero input in the case without calibration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ext Wave Wave.Lab Echo
open scoped Matrix

section

variable [Zoom]

/-! ## Electric readings -/

abbrev Spectrum2 := KMat 3 3

/-- Order of slots: derivative, derivative, electric, electric. -/
abbrev Spectrum4 := Fin 3 → Fin 3 → KMat 3 3

abbrev Spectrum := Spectrum2 × Spectrum4

abbrev Signal := K → Spectrum

namespace Spectrum

def dot (a b : Spectrum) : K :=
  EE.pair a.1 b.1 + ∑ i, ∑ j, EE.pair (a.2 i j) (b.2 i j)

/-- Pull back to axes given by the columns of Q. -/
def observe (Q : KMat 3 3) (a : Spectrum) : Spectrum :=
  (Qᵀ * a.1 * Q,
   fun i j => ∑ k, ∑ l, (Q k i * Q l j) • (Qᵀ * a.2 k l * Q))

end Spectrum

/-! ## Orientation -/

/-- Rodrigues rotation taking the third axis into unit direction n. -/
def orient (n : KV 3) : KMat 3 3 :=
  let b := skewAxle (cross3 (Pi.single 2 1) n)
  1 + b + (1 + n 2)⁻¹ • (b * b)

/-- Choice of axes based on a precession vector.
Used when A is nearly aligned (either direction) with the third axis.
-/
def getQ (A : KV 3) : KMat 3 3 :=
  orient (KSph.toSph ((A 2)⁻¹ • A)).1

/-- Rotation around the third axis. -/
def turntable (φ : K) : KMat 3 3 :=
  !![K.cos φ, -K.sin φ, 0; K.sin φ, K.cos φ, 0; 0, 0, 1]

/-! ## Calibration -/

/-- Data marking the clock and axial origin, for fillings with controls. -/
structure Marks where
  /-- Test functions. -/
  ticks : Fin 2 → Signal
  /-- Desired readings. -/
  target : KV 2
  /-- Resolution in time. -/
  radius : K
  /-- Resolution in angle. -/
  ang : K
  /-- Preconditioner for the calibration solve. -/
  inv : KMat 2 2

def Marks.step (M : Marks) (x : KV 2) : KV 2 :=
  ![M.radius * x 0, M.ang * x 1]

end

variable [Request] [Design] [Block] [Loom]

/-! ## Center of a regular filling -/

/-- Physical metric near the center (where phase has no effect). -/
def centerMetric (g : LabTen) (x : KV 4) : KMat 4 4 :=
  (kZ x ^ 2)⁻¹ • g 0 x

def lapse (g : LabTen) : K :=
  K.sqrt (-(centerMetric g 0) 0 0)

/-- Angular connection of a regular filling. Used when
Γⁱ₀ⱼ at the center is skew, constant in time.
Returns A such that this matrix is cross product by A. -/
def centerConn (g : LabTen) : KV 3 :=
  let Γ := EE.Spot.christ (centerMetric g) 0
  ![Γ 3 0 2, Γ 1 0 3, Γ 2 0 1]

/-! ## Operators -/

class Tidy where
  /-- The regular filling in center-normalized gauge. -/
  regular : Strip → Speed → WallTen → LabTen

export Tidy (regular)

class Portal where
  /-- Filling with the small body. When the marks are absent, supply
  zero control signal. -/
  grow : Pilot → Strip → Speed → WallTen → Option Marks → Signal → LabTen
  /-- For a calibrated filling, evaluate the electric observable.
  The last arguments are the control signal and the test signal. -/
  reading : Pilot → Strip → Speed → WallTen → Marks → Signal → Signal → K
  /-- Drive correction per unit physical mass. -/
  wallJ : Strip → Speed → WallTen → WallTen

export Portal (grow reading wallJ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
