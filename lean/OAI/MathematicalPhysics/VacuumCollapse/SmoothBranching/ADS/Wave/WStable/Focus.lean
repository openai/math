module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable.Lamp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate

/-!
# Jacobi fields in the observation windows

Contracts for `Loupe`. Compare ADS X (lifts of mode solutions). All here in **past laboratory coordinates**, compact
metrics. Also a time-zero signal.

The window is centered at observation time s. The profile J is close
to the free metric mode `canon`, and not quite independent of the choice
of window: when changing centers the coherent correction is a packet of
free waves. Its coefficient is given by the secular operator.
See `Loupe.Focuses` etc below.

The Jacobi property includes smooth vacuum defects up to the wall,
even for the corresponding pencils of metrics. The *linearized* defect
at the pump is very small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open Ultra WGeo Years
open scoped Real Topology Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
open scoped FastInstances.Euclidean
sb_fix_matrix

/-! ### Vacuum defects -/

/-- Smooth pencil and its vacuum defects (see `Soft.Geo.Skin.Pencil`). -/
structure Writes (g v : Rep) (r : ℝ → Rep) (x : V 4) : Prop where
  smooth : ContDiffAt ℝ ∞ g x
  var : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y
  resid : ContDiffAt ℝ ∞ (Function.uncurry r) (0, x)
  wall : defZ x = 0 → v x = 0
  symm : ∀ᶠ y in 𝓝 x, 0 ≤ defZ y → (g y).IsSymm ∧ (v y).IsSymm
  euler : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), 0 < defZ q.2 →
    Yard.Solves (g + q.1 • v) (r q.1) q.2

/-- Linearized vacuum defect. -/
def delta (r : ℝ → Rep) : Rep := fun x => deriv (fun t => r t x) 0

def FreeColumn (f : Pert) : Prop :=
  ∀ c : ℂ, ∃ r : ℝ → Rep, ∀ x, 0 ≤ defZ x →
    Writes bg (castHue c f) r x ∧ delta r x = 0

def conjugateM (g : CM 4) : CM 4 := g.map (starRingEnd ℂ)

def modulation (i : Tone) (t : ℝ) : ℂ := Complex.exp (Complex.I * i.freq * t)

/-- Properties of the reference wave fields. -/
class References [SecMetric] : Prop where
  smooth (i : Tone) (x : V 4) (hx : 0 ≤ defZ x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ i.light y
  free (i : Tone) : FreeColumn i.light
  shift (i : Tone) (x : V 4) (hx : 0 ≤ defZ x) (t : ℝ) :
    i.light (x + tx t 0) = modulation i (-t) • i.light x
  conj (i : Tone) (x : V 4) (hx : 0 ≤ defZ x) :
    i.flip.light x = conjugateM (i.light x)
  inv (i : Tone) (x : V 4) (hx : 0 ≤ defZ x) :
    pullBoth (i.light (Yard.flip x)) (-eta 4) = i.parity • i.light x
  free_sum [Request] [Design] [Moment] (v : Tune) : FreeColumn (xray v)
  med [Request] [Design] [Moment] (v : Tune) (x : V 4) (hx : 0 ≤ defZ x) :
    xray v x = revTime (med1 (Tune.data v)) x

/-! ### Jacobi modes -/

section
variable [Request] [Design] [Moment]

/-- Center within the long range. -/
def Active (s : ℝ) : Prop := |s| ≤ m ^ (-0.95 : ℝ)

/-- Test within a window. -/
def Within (s : ℝ) (x : V 4) : Prop :=
  |x 0 - s| ≤ d ^ (-3 : ℝ) ∧ 0 ≤ defZ x

namespace Loupe

variable [SecMetric] [Dial]

/-- Conditions at one point. -/
structure Sharp (L : Loupe) (z : Spool) (s : ℝ) (i : Cal) (x : V 4) : Prop where
  conj : L.J s i.flip x = conjugateM (L.J s i x)
  inv : pullBoth (L.J s i (Yard.flip x)) (-eta 4) = i.parity • L.J s i x
  smooth : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (L.J s i) y
  diff : jnorm 100 (L.J s i - canon i) x ≤ M ^ (0.469 : ℝ)
  step :
    jnorm 100 (fun y => L.J s i (y + tx (2 * π) 0) - L.J s i y) x ≤ M ^ (0.9 : ℝ)
  coherence (s' : ℝ) : Active s' → Within s' x →
    jnorm 100 (L.J s i - L.J s' i - (s' - s) • xray (z.rhs s (Tune.one i))) x ≤ M ^ (1.4 : ℝ)

/-- Free proximity, coherence, and the Jacobi property. -/
structure Focuses (L : Loupe) (z : Spool) (lab : Rep) : Prop where
  sharp {s : ℝ} {i : Cal} {x : V 4} :
    Active s → i.vol ≤ mid / 2 → Within s x → L.Sharp z s i x
  jacobi {s : ℝ} {i : Cal} : Active s → i.vol ≤ mid / 2 →
    ∀ c : ℂ, ∃ r : ℝ → Rep, ∀ x, Within s x →
      Writes lab (castHue c (L.J s i)) r x ∧ jnorm 100 (delta r) x ≤ M ^ (1.4 : ℝ) * ‖c‖
  free (i : Cal) (x : V 4) (hx : 0 ≤ defZ x) :
    ContDiffAt ℝ ∞ (canon i) x ∧ jnorm 100 (canon i) x ≤ M ^ (-0.011 : ℝ)

end Loupe
end

variable [SecMetric] [Request] [Design]

class ViewOK [Scene] [Dial] [Rack] [Puffer] [Lumen] : Prop where
  focuses : Ev (loupe.Focuses spool Yard.past)

/-! ### Reference signal -/

/-- Compactified gauge perturbation. Used with X vanishing near the wall;
there it is zero. -/
def sweep (X : V 4 → V 4) (x : V 4) : Mat 4 4 :=
  deriv (fun t : ℝ =>
    let f : V 4 → V 4 := fun y => y + t • X y
    (defZ x / defZ (f x)) ^ 2 • pull (bg (f x)) (jacmat f x)) 0

section
variable [Moment]

structure Echoes (u : Tune) (lab : Rep) : Prop where
  real : Tune.real u
  inv : Tune.inv u = u
  cut : Tune.cut low u = u
  small : ‖u‖ ≤ low
  fits : ∃ X : V 4 → V 4,
    ContDiff ℝ ∞ X ∧
    (∀ x, X (x + tx (2 * π) 0) = X x) ∧
    (∀ x, defZ x ≤ low⁻¹ → X x = 0) ∧
    (∀ x, jnorm 100 X x ≤ low) ∧
    ∀ x, Within 0 x →
      jnorm 100 (lab - bg - √M • (castHue 1 (xray u) + sweep X)) x ≤ M ^ (0.9 : ℝ)

end

class SignalOK [Scene] [Signal] [Puffer] : Prop where
  echoes : Ev (Echoes signal Yard.past)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.WStable
