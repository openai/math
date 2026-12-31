module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllPilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WAction.Skin.WaveWBaseActionSkin

/-!
# Screen kinematics and momentum

ADS. Inner units, in coordinates with
screen radius exactly 3. Works on any zoom.

* An adjustment (`Knob`) comprises a function on the sphere
  ($e^{2\psi}-1$, the excess conformal factor) and two scalars
  (lapse $L$ and axial connection $V$), at one instant.
* `gap` is the induced metric discrepancy.
* When it vanishes, `msg` gives the work covector on the adjustments.
  We use twice the normalization of the display,
  consistent with bulk variation `Ext.EE.density`. This work includes
  both counterterms of that display, i.e., the mean-curvature load
  and the offsets making the pilot critical.
* `clin`, `reply` are their linearizations at the pilot configuration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ext WAction
open scoped Matrix

variable [Zoom]

/-- Tensor in inner Cartesian coordinates (typically the physical
metric in inner units). -/
abbrev Inn := KV 4 → KMat 4 4

/-- Instantaneous adjustment; also dual data in the `Kin.pair` pairing. -/
abbrev Knob := (KS2 → K) × K × K

def Knob.point (n : KS2) (a : Knob) : K × K × K := (a.1 n, a.2)

namespace Kin

def stand : Knob := (0, 1, 0)

def pair (a b : Knob) : K :=
  (∫ᶻ n, a.1 n * b.1 n ∂kArea2) + a.2.1 * b.2.1 + a.2.2 * b.2.2

def face (T : K) (n : KS2) : KV 4 := ktx T ((3 : K) • n.1)

def conormal (x : KV 4) : KV 4 := -dr x

def tang (n : KS2) : KMat 4 4 :=
  1 - Matrix.vecMulVec (ktx 0 n.1) (ktx 0 n.1)

def cut (n : KS2) (g : KMat 4 4) : KMat 4 4 :=
  tang n * g * tang n

/-! ## Induced metric condition -/

def dframe (a : Knob) (n : KS2) : KMat 4 4 :=
  Matrix.vecMulVec (a.2.1 • dt + a.2.2 • axis (face 0 n)) dt

def frame (a : Knob) (n : KS2) : KMat 4 4 :=
  tang n + dframe (a - stand) n

def pin (p : Pilot) (a : Knob) (n : KS2) : KMat 4 4 :=
  (1 + a.1 n) • ((frame a n)ᵀ * p.g (face 0 n) * frame a n)

def dpin (p : Pilot) (a b : Knob) (n : KS2) : KMat 4 4 :=
  let A := frame a n
  let B := dframe b n
  let G := p.g (face 0 n)
  b.1 n • (Aᵀ * G * A) + (1 + a.1 n) • (Bᵀ * G * A + Aᵀ * G * B)

def gap (p : Pilot) (g : Inn) (a : Knob) (T : K) (n : KS2) : KMat 4 4 :=
  cut n (g (face T n)) - pin p a n

def clin (p : Pilot) (h : Inn) (b : Knob) (T : K) (n : KS2) : KMat 4 4 :=
  cut n (h (face T n)) - dpin p stand b n

/-! ## Work -/

def plastic (p : Pilot) (g : Inn) (T : K) (n : KS2) : KMat 4 4 :=
  let H := Skin.mean p.g conormal (face 0 n)
  let x := face T n
  let μ := EE.Spot.vol g
  Skin.mom μ g conormal x +
    (4/3 * H * Skin.area μ g conormal x) • Skin.tangent g conormal x

def field (p : Pilot) (g : Inn) (a b : Knob) (T : K) (n : KS2) : K :=
  9 * EE.pair (plastic p g T n) (dpin p a b n)

/-- Convert the work density to dual data by integrating the scalar coefficients. -/
def collect (F : Knob → KS2 → K) : Knob :=
  (F (1, 0, 0), integralZ kArea2 (F (0, 1, 0)), integralZ kArea2 (F (0, 0, 1)))

def draft (p : Pilot) (g : Inn) (a : Knob) (T : K) : Knob :=
  collect fun b => field p g a b T

/-- Work covector on adjustments at time T. -/
def msg (p : Pilot) (g : Inn) (a : Knob) (T : K) : Knob :=
  draft p g a T - draft p p.g stand 0

def dfield (p : Pilot) (g h : Inn) (a b c : Knob) (T : K) (n : KS2) : K :=
  difZ (fun t : K => field p (g + t • h) (a + t • b) c T n) 0 1

def dmsg (p : Pilot) (g h : Inn) (a b : Knob) (T : K) : Knob :=
  collect fun c => dfield p g h a b c T

def reply (p : Pilot) (h : Inn) (b : Knob) (T : K) : Knob :=
  dmsg p p.g h stand b T

end Kin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
