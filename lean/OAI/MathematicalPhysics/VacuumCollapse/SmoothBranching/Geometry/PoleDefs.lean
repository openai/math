module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates

/-!
# Stationary sheets and I pole conditions

Stationary formulas (both chambers). The angular wind is the generator of
the step dynamics. The gravity mark gives the contact rate at zeros of the
wind.

`Star`: chamber I, the stationary configuration after angular steering.
A height is a strict Lyapunov function between two source/sink poles,
with angular Jacobians and gravity prescribed at both poles.

`Pole`: chamber I source conditions in station form. Applies to **periodic**
sheets (not necessarily stationary). We use a strengthening by strict
short-block cone tests. See Za4.2, Xe2, [V] C7–8.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open Bichar

/-- Time-independent metric. No regularity. -/
def SteadyMetric (g : Met) : Prop :=
  ∀ t : ℝ, Bichar.shift t g = g

/-- Time-time coefficient at position x (time 0). -/
def timeSq (g : Met) (x : V 3) : ℝ :=
  g (tx 0 x) 0 0

namespace Sheet

variable (h : Sheet) (g : Met)

/-- Time independent sheet in a time independent metric. -/
structure CSS : Prop where
  valid : h.Valid g
  steady : SteadyMetric g
  static (t : ℝ) : h.shift t = h

def wind (x : V 3) : V 3 :=
  fderiv ℝ angle (h.phase 0 x).1 (Bichar.vel (g (h.pt 0 x)) (h.p 0 x))

/-- At a zero of the wind: stationary surface gravity `-∂r g_tt / (2 g_tr)`. -/
def grav (x : V 3) : ℝ :=
  -(fderiv ℝ (timeSq g) (h.phase 0 x).1 (angle x)) /
    (2 * bil (g (h.pt 0 x)) (tx 1 0) (tx 0 (angle x)))

/-- Constant radius sphere, covector normal with sign σ (±1). -/
def sphere (r σ : ℝ) : Sheet :=
  ⟨fun q => (r, σ • angle q.2)⟩

def N : V 3 := Pi.single 0 1
def hor (i : Fin 2) : V 3 := Pi.single i.succ 1

/-- Chamber I, polar prescriptions for a steered stationary model. -/
structure Star (κ : ℝ) (b : V 2) (k μ : ℝ) : Prop where
  css : h.CSS g
  facing : 0 < h.facing 0 N
  lyap (x : V 3) : rad x = 1 → x ≠ N → x ≠ -N → h.wind g x 0 < 0
  north : h.wind g N = 0
  south : h.wind g (-N) = 0
  north_D (i : Fin 2) :
    fderiv ℝ (h.wind g) N (hor i) = b i • hor i
  south_D (i : Fin 2) :
    fderiv ℝ (h.wind g) (-N) (hor i) = (-μ) • hor i
  north_grav : h.grav g N = κ
  south_grav : h.grav g (-N) = k

/-! ## Source angular eigenlines -/

/-- Cone around i-th axis, in projected coordinates (last two).
Positive sign is part of the test. -/
def InCone (i : Fin 2) (v : V 3) : Prop :=
  ∀ j : Fin 2, j ≠ i → |v j.succ| ≤ v i.succ / 20

def InConeStrict (i : Fin 2) (v : V 3) : Prop :=
  ∀ j : Fin 2, j ≠ i → |v j.succ| < v i.succ / 20

def coneDir (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- Angular eigenlines on an orbit, for the two slow rates.
Extending from initial vectors with Floquet weights makes periodicity
manifest. -/
structure Axes (P : ℝ) (src : ℝ → V 3) (b : V 2)
    (e : Fin 2 → ℝ → V 3) : Prop where
  period (i : Fin 2) : Function.Periodic (e i) P
  tang (i s) : src s ⬝ᵥ e i s = 0
  step (i s t) :
    h.jac g s (src s) t (e i s) = Real.exp (b i * (t-s)) • e i t
  cone (i s) : InConeStrict i (e i s)

/-- Short-block strict cone test. `i=1` is the faster expanding line
(forward), `i=0` the other. Test that cone vectors also display in
a wider cone in spatial position. -/
structure ConeTest (src : ℝ → V 3) : Prop where
  anglePos (s) : 0 < src s 0
  pPos (s) : 0 < h.p s (src s) 0
  cone (i : Fin 2) (s t : ℝ) (v : V 3) :
    src s ⬝ᵥ v = 0 → v ≠ 0 → InCone i v →
    coneDir i * (t-s) ∈ Set.Icc 1 2 →
    InConeStrict i (h.jac g s (src s) t v)
  display (i j : Fin 2) (s : ℝ) (v : V 3) :
    j ≠ i → src s ⬝ᵥ v = 0 → v ≠ 0 → InCone i v →
    let w := (fderiv ℝ (h.phase s) (src s) v).1
    |w j.succ| < w i.succ / 10

/-! ## Profiles -/

/-- Tangent growth on an orbit between two bounds, expressed by
weighted scores on **backward** blocks. -/
structure Turn (q : ℝ → V 3) (lo hi : ℝ) : Prop where
  lower : DecayAt (-1) (exponential (-lo) * h.b g) q
  upper : DecayAt (-1) (exponential hi * h.a g) q

/-- Numerical windows for source angular rates and sink contact rate. -/
structure PoleNumbers (a : ℕ) (κ : ℝ) (b : V 2) (k : ℝ) : Prop where
  valid : Frame.Rates.Valid (κ,b,0) a
  k_lo : κ + 0.002*κ^2 < k
  k_hi : k < κ + 0.02*κ^2

/-- Chamber I pole conditions for a periodic station. Time increases
in the shrinking direction. Source and sink contact rates κ,k are positive.
The source also has two slow expanding rates b. -/
structure Pole (P : ℝ) (a : ℕ) (src sink : ℝ → V 3)
    (κ : ℝ) (b : V 2) (k : ℝ) : Prop where
  valid : h.Valid g
  periodic : h.Periodic g P
  long : 1 ≤ P
  ns : h.NS g 1 src sink
  numbers : PoleNumbers a κ b k
  m_src : h.m g 0 (src 0) P = Real.exp (κ * P)
  m_sink : h.m g 0 (sink 0) P = Real.exp (k * P)
  turn_src : h.Turn g src (-2*Frame.common a*κ) (2*Frame.common a*κ)
  turn_sink : h.Turn g sink (-2*Frame.common a*κ) (-0.5*Frame.common a*κ)
  axes : ∃ e, h.Axes g P src b e
  cones : h.ConeTest g src
  near_src (t) : rad (src t - N) < (10^6:ℝ)⁻¹
  near_sink (t) : rad (sink t + N) < (10^6:ℝ)⁻¹

end Sheet

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
