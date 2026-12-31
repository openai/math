module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Blend
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Normal

/-!
# Aligning the backgrounds

This change of coordinates is used for the exit comparisons
(SB ADc2, ADS exit comparison). We begin with a `Backdrop`:
an all-time EF exterior and a smooth fill in common macroscopic
coordinates, centered on the desired event.

* The **fill** is put in normal coordinates near zero
  (see also `Map.Normal`). Gauge change `N`, cut off well inside the wall.
* On the exterior we make the same change of coordinates,
  except we cut it off further: near the body and also outside
  a big double cone. This gives the **cap** chart. The cutoff errors
  are small on comparison annuli since the linear normalization
  at zero is extra small.
* To prepare for seed insertion we make another gauge change
  on the exterior (`efBlend` in core units; interpolated to identity
  at fixed macroscopic radius). This gives the **seed** chart.
* Thus both exterior charts have the correct comparison to the new
  fill, including the **same** leading mass term towards the past cone.
  Also in seed coordinates we get this comparison for the opposite
  orientation.

`TransformAPI` (contract) constructs this data and gives the estimates.
For the seed solution the contract only covers unlimited core radii;
for smaller radii another argument will use the explicit coordinate
formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Canvas Launch Ultra Set Filter
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

@[expose] section

/-- Gauge for a map supported at small radius. -/
def inside (f : V 4 → V 4) : Gauge where
  map := f
  scale p :=
    if rad (sp p) < 1 then factor 1 p / factor 1 (f p)
    else 1

def nbump (p : V 4) : ℝ :=
  1 - switchFn (400 * (p 0 ^ 2 + rad (sp p) ^ 2))

def nmap (d : Backdrop) (p : V 4) : V 4 :=
  p + nbump p • (normal d.fill p - p)

variable [Request] [Design] [Moment]

/-- Radius above which we start the gauge change. -/
def buffer : ℝ := M ^ (-0.1 : ℝ) * m

def cbump (p : V 4) : ℝ :=
  switchFn (rad (sp p) / buffer - 1.2) *
    blendA ((p 0 / rad (sp p)) / 10 ^ 12)

def cmap (d : Backdrop) (p : V 4) : V 4 :=
  p + cbump p • (nmap d p - p)

def sbump (p : V 4) : ℝ := 1 - switchFn (10 * rad (sp p) - 0.3)

def smap (μ : ℝ) (p : V 4) : V 4 :=
  p + sbump p • (m • efBlend μ (m⁻¹ • p) - p)

end

/-- Gauge for the fill. -/
def N (d : Backdrop) : Gauge := inside (nmap d)

lemma N_def (d : Backdrop) : N d = inside (nmap d) := by
  exact Eq.refl _

variable [Request] [Design]

section
variable [Moment]

def cap (d : Backdrop) : V 4 → Mat 4 4 := (inside (cmap d)).act d.g

lemma cap_def (d : Backdrop) : cap d = (inside (cmap d)).act d.g := by
  exact Eq.refl _

def seed (d : Backdrop) : V 4 → Mat 4 4 := (inside (smap d.mass)).act (cap d)

lemma seed_def (d : Backdrop) : seed d = (inside (smap d.mass)).act (cap d) := by
  exact Eq.refl _

/-- New backgrounds. The station field can be populated independently. -/
@[expose] def stage (d : Backdrop) (st : Use → Station) : Arena where
  cap := cap d
  seed := seed d
  fill := (N d).act d.fill
  mass := d.mass
  gauss p := (factor 1 ((N d).map p) ^ 2)⁻¹
  station := st

end

variable [Scene]

structure Result (δ : ℝ) (d : Hy Backdrop) (a : Hy Arena) : Prop where
  N_small : Gauge.Small .base (M ^ (0.41 : ℝ)) (N d) (Canvas.tube 0.2)
  N_zero : Ev ((N d).map 0 = 0)
  N_far : Ev (∀ p : V 4, 1 ≤ rad (sp p) → (N d).Agree Gauge.ident p)

  cap_far : Ev (∀ p : V 4, 1 ≤ rad (sp p) → a.cap =ᶠ[𝓝 p] d.g)
  cap_near : Ev (∀ p : V 4, rad (sp p) ≤ buffer → a.cap =ᶠ[𝓝 p] d.g)
  world : World δ a.cap

  same_far : Ev (∀ p : V 4, 1 ≤ rad (sp p) → a.cap =ᶠ[𝓝 p] a.seed)
  seed_blend : Ev (∀ p : V 4, 11000 ≤ rad (sp p) → m * rad (sp p) ≤ 0.03 →
    corePhysical a.seed =ᶠ[𝓝 p] Coord.pullback (efBlend d.mass) (corePhysical a.cap))
  seed_solution {p : Hy (V 4)} :
    m ≺ rad (sp p) → Ev (rad (sp p) ≤ π / 2) → Ev (Solution 1 ∞ a.seed p)

  alignment (u : Use) :
    Alignment (a.ext u) (a.orientedFill u) (a.orientedGauss u) a.mass

class TransformAPI : Prop where
  result {δ : ℝ} {d : Hy Backdrop} (h : Backdrop.IsModel δ 0.42 d)
    (st : Hy (Use → Station)) :
    Result δ d (stage d st)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map
