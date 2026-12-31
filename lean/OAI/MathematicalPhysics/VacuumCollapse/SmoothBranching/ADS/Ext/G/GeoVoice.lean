module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# Geometry from the core wave problem

Body coordinates: `(t,x)`, `χ=|x|`, cosine compactification at χ=π/2,
future convention. Divide both coordinates by `size` for compact
units; then `r` is spatial radius. Here we describe the transition to
body coordinates, and body fields from the wave solution (at neutral
dial, at scale of the block). This is **before** calibrating by the
stationary linear response; in particular there will be a second
choice of body chart.

* `Weave`: chart and wall prescriptions
* `Voice`: data from this stage
* `Voice.Performance`: the chart, compact metric and expansions;
  fog term in the expansion is further specified separately

Core coordinates (the lab disk) have compactifier `kZ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block]

/-- Pull maps from body to core. -/
structure Weave where
  pull : KV 4 → KV 4
  push : KV 4 → KV 4
  yaw : K
  lam : K

namespace Weave
variable (w : Weave)

abbrev size : K := mon (s 800)

/-- Radius for cutting off the gauge correction. -/
def rc : K := mon (-((s 400 : ℝ) * c 180))

def r (x : KV 4) : K := srad x / size

/-- Compact-unit variables. -/
def inner (x : KV 4) : KV 4 := size⁻¹ • x

def coreChi (y : KV 4) : K := 2 * K.arctan (srad y)

def wall (y : KV 4) : KV 4 :=
  rot (w.yaw * y 0) (ktx (w.lam * y 0) (coreChi y • sdir y))

def ratio (x : KV 4) : K :=
  if srad x ≤ 0.2 then K.cos (srad x) / kZ (w.pull x) else 1

def factor (x : KV 4) : K := w.ratio x ^ 2

/-- Transform a compactified metric / perturbation from core.
Both the chart and conformal change are in this recipe. -/
def weft (g : KV 4 → KMat 4 4) (x : KV 4) : KMat 4 4 :=
  let J := Cal.Jac w.pull x
  w.factor x • (Jᵀ * g (w.pull x) * J)

def short : K := w.lam * K.pi

def angle : K := w.yaw * K.pi

variable [Loom] [Dress] [Beacon]

def period : K := w.lam * Launch.loop

def spin : K := -(Dress.speed.Ω 2 + w.yaw) / w.lam

def rate : K := (1 + Dress.speed.d0) / w.lam

def lo (u : K) : K := size * (3 + u * mon Beacon.pilot.width)

def hi : K := K.pi / 2 + mon (s 850)

def body6 : Set (KV 4) :=
  {x | srad x ∈ Set.Icc (lo 6) (K.pi/2)}

/-- Through a wall halo. -/
def bodyWide : Set (KV 4) :=
  {x | srad x ∈ Set.Icc (lo 6) hi}

def coreWide : Set (KV 4) :=
  {y | Launch.edge 6 ≤ srad y ∧ coreChi y ≤ hi}

end Weave

/-- Body fields. Time argument for `fog` and `ray` in macro units,
spacetime argument for `fog` in compact units. -/
class Voice where
  chart : Weave
  radius : K → K
  fill : KV 4 → KMat 4 4
  fog : K → KV 4 → KMat 4 4
  ray : K → KV 3

namespace Voice
open Weave

variable [Loom] [Beacon] [Dress] [Voice]

/-- The compactified metric, through the wall. -/
def g : KV 4 → KMat 4 4 :=
  chart.weft (Launch.central Dress.z₀)

def screw (j : K) (x : KV 4) : KV 4 :=
  rot (j * chart.angle) (shiftT (j * chart.short) x)

/-- Pilot in compact-unit arguments. -/
def station (x : KV 4) := Beacon.pilot.g (inner x)

def massDiag (x : KV 4) : KMat 4 4 :=
  (Beacon.pilot.mass / r x) • monopole (sdir x)

/-- Empty cylinder minus Minkowski, formula for χ>0. -/
def bend (x : KV 4) : KMat 4 4 :=
  ((K.sin (srad x) / srad x)^2 - 1) •
    (1 - KerrK.square dt - KerrK.square (dr x))

abbrev distantFee : ℝ := (s 400 : ℝ) * c 165

def path (x : KV 4) (a : K × K × KV 3) : KV 4 :=
  rot a.2.1 (ktx (x 0 + a.1) (ksp x + srad x • a.2.2))

/-- Time and axial widths in addition to the annulus width. -/
def band : Set (K × K × KV 3) :=
  {a | High (c 190) a.1 ∧ High (s 260) a.2.1 ∧ High Beacon.pilot.width a.2.2}

def distantDisc (x : KV 4) : Set (KV 4) :=
  {y | High distantFee (y 0 - x 0) ∧ High distantFee ((srad x)⁻¹ • (ksp y - ksp x))}

structure Performance : Prop where
  -- Timing (the seat comparison is stated separately)
  yaw : Price (0.436 * s 600) chart.yaw
  lam : Price (0.436 * s 600) (chart.lam - 1)
  spin : Price (0.436 * s 600) chart.spin
  rate : Price (0.436 * s 600) (chart.rate - 1)
  closure : IntK (chart.yaw * Dress.D / 2)

  -- Chart
  pull : RegularZ (s 840) chart.pull bodyWide
  push : RegularZ (s 840) chart.push coreWide
  pull_push : ∀ y ∈ coreWide, chart.push y ∈ bodyWide ∧ chart.pull (chart.push y) = y
  push_pull : ∀ x ∈ bodyWide, chart.pull x ∈ coreWide ∧ chart.push (chart.pull x) = x
  radius_eq : ∀ x ∈ bodyWide, srad (chart.pull x) = radius (srad x)
  injective : (Set.Icc (lo 6) hi).InjOn radius
  near : ∀ x ∈ bodyWide, r x ≤ 5 → srad x = 2 * srad (chart.pull x)
  away : ∀ x ∈ bodyWide, 10 ≤ r x → srad x = coreChi (chart.pull x)
  wall : ∀ x ∈ bodyWide, 0.4 ≤ srad x → chart.wall (chart.pull x) = x
  antipode : ∀ x ∈ bodyWide, chart.pull (parity x) = parity (chart.pull x)
  deck : ∀ x ∈ bodyWide, ∀ j, IntK j →
    chart.pull (shiftT (j * chart.period) x) = shiftT (j * Launch.loop) (chart.pull x)

  time : ∀ x ∈ bodyWide,
    Price (0.4 * s 600) (x 0 - chart.wall (chart.pull x) 0)
  place : ∀ x ∈ bodyWide,
    Price (0.4 * s 600) ((srad x)⁻¹ • ksp (x - chart.wall (chart.pull x)))
  jac : ∀ y ∈ coreWide, Price (0.4 * s 600) (Cal.Jac chart.push y - Cal.Jac chart.wall y)

  time_only : ∀ x ∈ body6, ∀ y ∈ body6, r x ≤ 5 → r y ≤ 5 → x 0 = y 0 →
    chart.pull x 0 = chart.pull y 0
  pull_wide : ∀ x ∈ body6, r x ≤ 5 → Hol (fun a => chart.pull (path x a)) band

  -- Metric
  reg : RegularZ (s 840) g body6
  screw_eq : ∀ x ∈ body6, r x ≤ 2 * rc → ∀ j, IntK j →
    g (screw j x) = rotM (j * chart.angle) * g x * (rotM (j * chart.angle))ᵀ
  compact : ∀ x ∈ body6, r x ≤ 2 * rc → Hol (fun a => g (path x a)) band
  distant : ∀ x ∈ body6, rc / 3 ≤ r x → Hol g (distantDisc x)

  -- Expansions
  tide : ∀ x ∈ body6, r x ≤ 2 * rc →
    Price (2.5 * s 800)
      (((K.cos (srad x))^2)⁻¹ • g x - station x - size^2 • fog (x 0) (inner x))
  far : ∀ x ∈ body6, rc / 3 ≤ r x →
    Price ((s 400 : ℝ) * c 170) (((srad x)^2)⁻¹ • (g x - station x - bend x))
  fill_reg : RegularZ distantFee fill body6
  fill_gap : ∀ x ∈ body6, Price (0.436 * s 600) (fill x - keta 4 - bend x)
  leading : ∀ x ∈ body6, rc / 3 ≤ r x →
    Price (-distantFee)
      ((size + (r x ^ 2)⁻¹)⁻¹ • (g x - fill x - massDiag x))

end Voice

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
