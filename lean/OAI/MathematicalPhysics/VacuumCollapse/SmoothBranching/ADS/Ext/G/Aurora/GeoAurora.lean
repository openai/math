module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllRound
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Ridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanWidth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Stationary band continuation

AdS photon geometry. We gather here the stationary pilot data for use
in the exterior optical construction. In particular a polar metric
continues the station across a whole band; `Log` captures the departure
from Kerr there in a form useful even for almost-equatorial actions.
We subsequently also have to work with *time-dependent* perturbations
on the band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Ultra
open scoped Matrix

variable [Request] [Design] [Block]

/-- Stationary data. In particular the height for the round chart,
and a polar stationary metric (BL, not round). -/
class Aurora where
  mass : Hy ℝ
  height : KV 3 → K
  sky : KV 4 → KMat 4 4

namespace Aurora

abbrev width : ℝ := T.sVal + s 271

abbrev gap : K := mon width

def yard : Set (KV 4) :=
  {x | (x 2 - 3) / T.sZ ∈ Set.Icc 0.045 1.08 ∧ |x 3| ≤ 1.55}

def blackSpin : K := K.sqrt 3 * T.sZ / 2

def distTo (r : K) (x : KV 4) : K :=
  K.sqrt (3 * (x 2 - r)^2 + 9 * x 3 ^ 2)

def error (g : KV 4 → KMat 4 4) (r : K) (L : KMat 4 4) (x : KV 4) : KMat 4 4 :=
  g x - KerrK.polarBL blackSpin x - (T.hZ^2 * K.log ((distTo r x)⁻¹)) • L

def light : KV 4 := vec4 (K.sqrt 27) (-1) 0 0

def rayWeight (L : KMat 4 4) : K :=
  light ⬝ᵥ (L *ᵥ light)

structure LogEst (g : KV 4 → KMat 4 4) (r : K) (L : KMat 4 4) : Prop where
  center : |r - 3| ≤ 0.024 * T.sZ
  symm : L.IsSymm
  coeff : Price 0 L
  pos : 0 < rayWeight L
  low : Low 0 (rayWeight L)
  rough : ∀ x ∈ yard, ∀ j ≤ 2, ∀ v : Fin j → KV 4, Price 0 v →
    Price (2 * T.hVal) ((distTo r x)^j • iterZ j (error g r L) x v)
  sharp : ∀ x ∈ yard, Price (s 350) (x 3) →
    ∀ j ≤ 2, 1 ≤ j → ∀ v : Fin j → KV 4, Price 0 v →
    Price (2 * T.hVal + s 280) ((distTo r x)^j • iterZ j (error g r L) x v)

/-- Logarithmic term with positive weight at the chosen photon direction;
weighted error estimates. -/
def Log (g : KV 4 → KMat 4 4) : Prop :=
  ∃ r L, LogEst g r L

def revTF : KMat 4 4 :=
  Matrix.diagonal (vec4 (-1) (-1) 1 1)

def revY : KMat 4 4 :=
  Matrix.diagonal (vec4 1 1 1 (-1))

variable [Aurora]

def boost (y : K) : K :=
  height (unit 0 y)

def port (x : KV 4) : KV 4 :=
  vec4 (x 0) (x 1) (x 2 + boost (x 3)) (x 3)

/-- In round polar coordinates. -/
def round (x : KV 4) : KMat 4 4 :=
  let J := Cal.Jac port x
  Jᵀ * sky (port x) * J

/-- Stationary band conditions (before identifying any pilot). -/
class Sound : Prop where
  height_ok : Height width height
  boost_mem (y : K) : boost y ∈ Set.Icc (0.06 * T.sZ) (0.4 * T.sZ)
  boost_even (y : K) : boost (-y) = boost y
  boost_bound (y : K) : ∀ j ≤ 2, ∀ v : Fin j → K, Price 0 v →
    Price (s 360) (iterZ j boost y v)
  reg : RegularZ width sky yard
  symm : ∀ x ∈ yard, (sky x).IsSymm
  stationary : ∀ x ∈ yard, ∀ t φ, sky (vec4 t φ (x 2) (x 3)) = sky x
  reflect_tf : ∀ x ∈ yard, sky (revTF *ᵥ x) = revTF * sky x * revTF
  reflect_y : ∀ x ∈ yard, sky (revY *ᵥ x) = revY * sky x * revY
  log : Log sky

end Aurora

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
