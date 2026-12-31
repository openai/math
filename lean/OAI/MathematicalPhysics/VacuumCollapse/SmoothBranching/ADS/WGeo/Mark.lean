module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Yard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.Core

/-!
# Rates for rays through the yard metric

Contract for use in the reversal proof.

* We speak of **past** for increasing yard time, **future** for the
  other direction. We use the positive Hamiltonian.
* `mark` is the momentum map between marked vertex times. It is
  the same in north- and south-based labels.
* Precise rate bounds (compare ADS Y setup):
  - The energy declines at least at the nominal rate (in slow time,
    and pastward) on the marked family.
  - On the full ray space a weighted energy has an arbitrarily small
    upper growth rate pastward.
  - Stretching on the marked family has an arbitrarily small upper
    rate futureward (measure energy *ratios* in this stretching test).
* For the shear, see finite order of angular shear in ADS, and its use in
  the jets of the early fronts. We include a quantitative test for
  early returns in the actual metric.

`YardOptics` is the contract, for both the line and the circle.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Years
open scoped Real Matrix Matrix.Norms.Elementwise ContDiff

namespace Ray

open Yard (time)

/-- Positive past-time ray, momentum at the second mark time, starting
at the north pole at the first mark time. Frame components throughout;
in particular projectively invariant labels. Used also for k ≤ j. -/
def mark (g : Metric) (j k : ℤ) (p : V 3) : V 3 :=
  (flow g .pos (time j) (time k) (1, p)).2

/-- Exact radial returns. -/
structure Returns (g : Metric) (T : ℝ) : Prop where
  vertex {j : ℤ} (hj : |time j| ≤ T) (q : S3) (hq : q = 1 ∨ q = -1) :
    g (time j, q) = ESU.eta
  gauss {j : ℤ} (hj : |time j| ≤ T) (q : S3) (hq : q = 1 ∨ q = -1)
      (t : ℝ) (ht : |t| ≤ 1 / 5) (n : S2) :
    flow g .pos (time j) (time j + t) (q, n.1) = (S3.polar t n * q, n.1)
  ray {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T)
      (q : S3) (hq : q = 1 ∨ q = -1) (p : V 3) (hp : p ≠ 0) :
    flow g .pos (time j) (time k) (q, p) =
      (if (k - j) % 2 = 0 then q else -q, mark g j k p)
  smooth {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T)
      (p : V 3) (hp : p ≠ 0) :
    ContDiffAt ℝ ∞ (mark g j k) p
  cocycle {i j k : ℤ} (hi : |time i| ≤ T) (hj : |time j| ≤ T) (hk : |time k| ≤ T)
      (p : V 3) (hp : p ≠ 0) :
    mark g j k (mark g i j p) = mark g i k p

def InBand (p : V 3) : Prop := 0.01 ≤ rad p ∧ rad p ≤ 10

variable [Request] [Design]

section

variable [Tempo]

/-- Weighted frequency functional. We allow it indexed by vertex time,
and only consume its values on even sections via the two-step bound. -/
structure Weight (g : Metric) (T L : ℝ) (w : ℤ → Point → ℝ) : Prop where
  lower (j : ℤ) (x : Point) : rad x.2 / L ≤ w j x
  upper (j : ℤ) (x : Point) : w j x ≤ rad x.2 * L
  degree (j : ℤ) (x : Point) (a : ℝ) (ha : 0 < a) :
    w j (x.1, a • x.2) = a * w j x
  lip (j : ℤ) (x y : Point) (hx : InBand x.2) (hy : InBand y.2) :
    |w j x - w j y| ≤ L * ‖pack x - pack y‖
  step (j : ℤ) (hj : |time j| ≤ T) (hk : |time (j + 2)| ≤ T)
      (he : j % 2 = 0) (x : Point) (hx : x.2 ≠ 0) :
    w (j + 2) (flow g .pos (time j) (time (j + 2)) x)
      ≤ Real.exp (2 * π * sigma / (c 9 : ℝ)) * w j x

/-- Stretching bound on the marked family. We measure infinitesimal
variations of momentum relative to the scale of momentum. -/
def Tilt (f : V 3 → V 3) (w : V 3 → Mat 3 3) (rate : ℝ) : Prop :=
  ∀ (p : V 3), p ≠ 0 → ∀ v : V 3,
    let v' := fderiv ℝ f p v
    bil (w (f p)) v' v' ≤ (Real.exp rate * rad (f p) / rad p) ^ 2 * bil (w p) v v

/-- Metric controlling stretching. -/
structure FrameBound (g : Metric) (T L : ℝ) (w : V 3 → Mat 3 3) : Prop where
  symm (p : V 3) : (w p).IsSymm
  lower (p v : V 3) : rad v ^ 2 / L ≤ bil (w p) v v
  upper (p : V 3) : ‖w p‖ ≤ L
  degree (p : V 3) (a : ℝ) (ha : 0 < a) : w (a • p) = w p
  lip (p q : V 3) (hp : InBand p) (hq : InBand q) : ‖w p - w q‖ ≤ L * ‖p - q‖
  future (j : ℤ) (hj : |time j| ≤ T) (hk : |time (j + 1)| ≤ T) :
    Tilt (mark g (j + 1) j) w (π * sigma / (c 9 : ℝ))
  past (j : ℤ) (hj : |time j| ≤ T) (hk : |time (j + 1)| ≤ T) :
    Tilt (mark g j (j + 1)) w (π * sigma * (c 160 : ℝ))

/-- Exact rates on returns. -/
structure Rates (g : Metric) (T L : ℝ) : Prop extends Returns g T where
  energy {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T)
      (hle : j ≤ k) (p : V 3) (hp : p ≠ 0) :
    rad (mark g j k p) ≤ rad p * Real.exp (-1.001 * sigma * (time k - time j))
  energy_rev {j k : ℤ} (hj : |time j| ≤ T) (hk : |time k| ≤ T)
      (hle : k ≤ j) (p : V 3) (hp : p ≠ 0) :
    rad (mark g j k p) ≤ rad p * Real.exp ((c 160 : ℝ) * sigma * (time j - time k))
  has_weight : ∃ w, Weight g T L w
  has_frame : ∃ w, FrameBound g T L w

variable [Moment]

/-- Trace-free Hessian of the energy factor on the direction sphere,
written in ambient components (as a function of ambient momentum). -/
def shear (f : V 3 → V 3) (i j : Fin 3) (p : V 3) : ℝ :=
  let F := fun p => rad (f p)
  pd i (pd j F) p - (∑ k : Fin 3, pd k (pd k F) p) / 2 *
    (rad p * pd i (pd j rad) p)

/-- Height factor for early tests. -/
def height : ℝ := N ^ ((c 175 : ℝ) * chi)

/-- Early vertex time. -/
def EarlyMark (j : ℤ) : Prop := 0 ≤ j ∧ sigma * time j ≤ 5 * chi * Real.log N

/-- Finite type of shear, and size, for early returns. -/
structure EarlyTest (g : Metric) : Prop where
  shear {k : ℤ} (hk : EarlyMark k) (hpos : 0 < k) (p : V 3) (hp : InBand p) :
    ∃ (l : List (Fin 3)) (i j : Fin 3), l.length ≤ 4 ∧
      height⁻¹ ≤ |pds l (Ray.shear (mark g k 0) i j) p|
  size {j k : ℤ} (hj : EarlyMark j) (hk : EarlyMark k) (p : V 3) (hp : InBand p) :
    rad (mark g j k p) ≤ height
  deriv {j k : ℤ} (hj : EarlyMark j) (hk : EarlyMark k) (p : V 3) (hp : InBand p) :
    ‖fderiv ℝ (mark g j k) p‖ ≤ height

/-- Direction and reciprocal-energy map. -/
def view (p : V 3) : V 3 × ℝ := (dir p, (rad p)⁻¹)

/-- Upper bounds for derivatives of the direction and reciprocal
energy map of marked returns, in the **future** direction. -/
def ViewTest (g : Metric) (T : ℝ) (i : ℕ) (L : ℝ) : Prop :=
  ∀ (j k : ℤ), |time j| ≤ T → |time k| ≤ T → k ≤ j →
    sigma * (time j - time k) ≤ 2 * -Real.log m →
    ∀ (p : V 3), InBand p → jnorm i (view ∘ mark g j k) p ≤ L

end

variable [Scene] [Pace]

/-- Package of optical estimates on an interval |t| ≤ T. Rate
losses and jet bounds are polynomial even at scale d. -/
structure Optics (g : Hy Metric) (T : Hy ℝ) : Prop where
  close : Close g
  returns : Ev (Returns g T)
  rates : ∃ a : ℝ, 0 < a ∧ Ev (Rates g T (d ^ (-a)))
  early : Ev (EarlyTest g)
  view (i : ℕ) : ∃ a : ℝ, Ev (ViewTest g T i (d ^ (-a)))

end Ray

variable [Request] [Design] [Scene] [Pace] [Yard]

/-- Optical contract. -/
class YardOptics : Prop where
  long : Ray.Optics Yard.sky Yard.reach
  circ : Ray.Optics Yard.dome Yard.span

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
