module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyGeoAmbient
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.FG.WaveWBaseActionFG

/-!
# The rotating background

Time rescaling and the simultaneous rotation to the lab frame, over a field
with local calculus and circle functions. Geometry and vacuum equations for
the shifted empty disk, in particular for ADS detuning computations.

We only need smoothness at fixed axis (variable speed allowed). In this
generality smoothness with respect to all three components of angular velocity
at zero is not assumed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix Cal Cal.Circle Hyp Ext.EE.Spot

section
variable {F : Type} [Field F] [Streets F] [Cal.Circle F]

/-- Rotation with generator `ω`, right-hand rule. -/
def rotation (ω : V3 F) (t : F) : M3 F :=
  let C := crossMat (unit ω)
  let x := radius ω * t
  1 + sin x • C + (1 - cos x) • (C * C)

/-- Lab → inertial disk map. -/
def screw (d : F) (ω : V3 F) (x : V4 F) : V4 F :=
  put ((1 + d) * x 0) (rotation ω (-x 0) *ᵥ tail x)

/-- Inertial → lab. -/
def unscrew (d : F) (ω : V3 F) :=
  screw ((1 + d)⁻¹ - 1) ((-(1 + d)⁻¹) • ω)

/-- Screw differential in tangential collar frames. -/
def wscrew (d : F) (ω : V3 F) (t : F) (w : V3 F) : M3 F :=
  rotation ω (-t) * wtilt d ω w

end

local macro "∀ᴄ " F:ident ppSpace bs:bracketedBinder* ", " t:term : term =>
  `(∀ {$F : Type} [Field $F] [LinearOrder $F] [IsStrictOrderedRing $F] [Algebra ℚ $F]
      [Streets $F] [Spots $F $F] [City $F] [Laws $F $F] [Cal.Circle $F] [CircleLaw $F]
      $bs:bracketedBinder*, $t)

class ShiftAPI : Prop where
  -- Rotations
  cross_mulVec : ∀ᴄ F (ω x : V3 F), crossMat ω *ᵥ x = spin ω x
  rotation_zero : ∀ᴄ F (ω : V3 F), rotation ω 0 = 1
  rotation_add : ∀ᴄ F (ω : V3 F) (t s : F), rotation ω (t + s) = rotation ω t * rotation ω s
  rotation_neg : ∀ᴄ F (ω : V3 F) (t : F), rotation ω (-t) = (rotation ω t)ᵀ
  rotation_axis : ∀ᴄ F (ω : V3 F) (t : F), rotation ω t *ᵥ ω = ω
  rotation_orth : ∀ᴄ F (ω : V3 F) (t : F), (rotation ω t)ᵀ * rotation ω t = 1
  det_rotation : ∀ᴄ F (ω : V3 F) (t : F), (rotation ω t).det = 1
  rotation_zero_axis : ∀ᴄ F (t : F), rotation 0 t = 1
  rotation_smul : ∀ᴄ F (ω : V3 F) (s t : F), rotation (s • ω) t = rotation ω (s * t)
  rotation_cross : ∀ᴄ F (ω : V3 F) (t : F),
    rotation ω t * crossMat ω = crossMat ω * rotation ω t
  nice_rotation : ∀ᴄ F (ω : V3 F) (t : F), niceAtM (rotation ω) t
  dot_rotation : ∀ᴄ F (ω : V3 F) (t : F),
    dotM (rotation ω) t = crossMat ω * rotation ω t

  -- Screw maps
  nice_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F), niceV (screw d ω) x
  jac_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F),
    Jac (screw d ω) x = border (rotation ω (-x 0)) * tilt d ω (tail x)
  det_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F), (Jac (screw d ω) x).det = 1 + d
  unscrew_screw : ∀ᴄ F {d : F} (_hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F),
    unscrew d ω (screw d ω x) = x
  screw_unscrew : ∀ᴄ F {d : F} (_hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F),
    screw d ω (unscrew d ω x) = x
  screw_zero : ∀ᴄ F (x : V4 F), screw 0 0 x = x
  radius_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F),
    radius (tail (screw d ω x)) = radius (tail x)
  z_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F), z (screw d ω x) = z x
  screw_pt : ∀ᴄ F (d : F) (ω : V3 F) (y t : F) (w : V3 F),
    screw d ω (pt y t w) = pt y ((1 + d) * t) (rotation ω (-t) *ᵥ w)
  screw_frame : ∀ᴄ F (d : F) (ω : V3 F) (y t : F) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    Jac (screw d ω) (pt y t w) * frame y w =
      frame y (rotation ω (-t) *ᵥ w) * border (wscrew d ω t w)
  det_wscrew : ∀ᴄ F (d : F) (ω : V3 F) (t : F) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    (wscrew d ω t w).det = 1 + d

  -- Shifted background
  pull_screw : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F),
    (Jac (screw d ω) x)ᵀ * g (screw d ω x) * Jac (screw d ω) x = shift d ω x
  shift_zero : ∀ᴄ F, shift 0 0 = (g : V4 F → M4 F)
  det_shift : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F),
    (shift d ω x).det = -(factor (tail x) ^ 6) * (1 + d)^2
  vol_shift : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F),
    vol (shift d ω) x = factor (tail x) ^ 3 * |1 + d|
  radial_shift : ∀ᴄ F (d : F) (ω : V3 F) (x : V4 F), FG.Radial (shift d ω) x
  gamma_shift : ∀ᴄ F (d : F) (ω : V3 F) {y : F} (_hy : |y| < 2) (t : F)
      {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    FG.gamma (shift d ω) y t w = (wtilt d ω w)ᵀ * tang y w * wtilt d ω w
  coef_three_shift : ∀ᴄ F (d : F) (ω : V3 F) (t : F) {w : V3 F} (_hw : w ⬝ᵥ w = 1),
    FG.coef 3 (shift d ω) t w = 0
  metric_shift : ∀ᴄ F {d : F} (_hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F),
    IsMetricAt (shift d ω) x
  N_shift : ∀ᴄ F {d : F} (_hd : 1 + d ≠ 0) (ω : V3 F) (x : V4 F),
    WAction.N z (shift d ω) x = 0
  N_g : ∀ᴄ F (x : V4 F), WAction.N z g x = 0

export ShiftAPI
  (cross_mulVec rotation_zero rotation_add rotation_neg rotation_axis rotation_orth det_rotation
   rotation_zero_axis rotation_smul rotation_cross nice_rotation dot_rotation nice_screw jac_screw
   det_screw unscrew_screw screw_unscrew screw_zero radius_screw z_screw screw_pt screw_frame
   det_wscrew pull_screw shift_zero det_shift vol_shift radial_shift gamma_shift coef_three_shift
   metric_shift N_shift N_g)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Collar
