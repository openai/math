module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.PayDress
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneFields
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorGLaunchBeacon

/-!
# Data used to make the family for prepayment

ADS I-price (rounded solution), G-end.

See `Dress` for basic definitions: we vary satellite amplitudes at
the rounded station, with fillings with the screen and small body.
Here we describe further data used to make that family, and to tell
us which localization properties and estimates we can use.

This includes a fixed cut for launch: it's actually taken from
the station *before* rounding. We will be able to keep it when
paying for waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Lab Screen

variable [Request] [Design] [Block] [Loom]

/-- Data for the family, including calibration marks
and the actual (small) control. -/
class Draw where
  plan : ℝ → Echo.Plan
  target : Dial → WallTen
  marks : Marks
  χ : Signal
  cut : KS2 → K

variable [Beacon] [Tidy] [Portal] [Draw] [Dress]

namespace Draw

/-- Plan usable for the whole domain. -/
def topPlan : Echo.Plan := plan (1 + a₁)

/-- Reference regular metric at each dial. -/
def reg (z : Dial) : LabTen := regular topPlan.s Dress.speed (target z)

def Q (z : Dial) : KMat 3 3 := getQ (centerConn (reg z))

def glass (z : Dial) : WGeo.Glass := WGeo.glass Dress.speed.ν (reg z)

def splice (z : Dial) : WGeo.Glass := WGeo.splice (glass z) cut

end Draw

/-- Properties of the data and the family.

Thanks to our choice of calibrations and controllers we can use the
solver with the given plan at any permitted tier. That will let us
activate fresh satellites, and also keep width control at sites
that stay dormant. -/
class DrawOK : Prop where
  eq_grow (z : Dial) :
    Dress.g z = grow Beacon.pilot Draw.topPlan.s Dress.speed
      (Draw.target z) (some Draw.marks) Draw.χ
  enabled {z p} : Vol z → DialTier p z →
    Enabled Beacon.pilot (c 114) (Draw.plan p) Dress.speed
      (Draw.target z) (some Draw.marks) Draw.χ
  stationary : drive Dress.speed (Dress.g Dress.z₀) = 0
  plan_ext (p) : (Draw.plan p).ext = false
  plan_s (p) : (Draw.plan p).s = Draw.topPlan.s
  plan_p (p) : (Draw.plan p).p = p
  plan_u (p) : (Draw.plan p).g.u 0 ≠ 0
  plan_q (p) : (Draw.plan p).g.q 0 = 0
  twist {z z' φ} : Vol z → Vol z' → Twist φ z z' →
    ∀ θ, Draw.target z' θ = Draw.target z (θ + φ)
  near {z} : Vol z → Price (s 830 : ℝ) (Draw.target z - Draw.target Dress.z₀)
  arc {z} : FullLine z → Arc (fun t => Draw.target (z t))
  Q_near {z} : Vol z → Price (0.45 * lumen) (Draw.Q z - 1)
  electric : ∃ t j, j ≠ 2 ∧ ¬ High (lumen + c 169)
    ((Spectrum.observe (Draw.Q Dress.z₀) (optic (Draw.reg Dress.z₀) t)).1 2 j)
  cut_even (n) : Draw.cut (-n) = Draw.cut n
  cut_reg : RegularZ (1 + 3 * a₁ / 5) Draw.cut Set.univ
  cut_near {z} : Vol z → ∀ σ n, Price (20 * life) ((Draw.glass z).cut σ n - Draw.cut n)
  face_near {z} : Vol z →
    ∀ σ θ χ n, χ ∈ WGeo.Glass.band →
      Price (20 * life)
        ((Draw.glass z).face σ θ χ n - (Draw.glass Dress.z₀).face σ θ χ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr
