module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Plot

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner

set_option autoImplicit false

@[expose] public section
noncomputable section

/-!
# Screen: actual evaluation on the diamond

The regular part of a coil is evaluated just as in the global exterior
construction. For the singular fields we use linear blending at radius `a³`.
In particular this includes blending the phases *before* exponentiating
(compare the bounds in [V] K1.4).

We evaluate finite series. The dimensionless amplitude always multiplies
`a⁴/s` with `s` the screen scale (on the outer part of the blend, the radius; the
blend cutoff leaves a margin). An auxiliary parameter `y` is included to take
first variations (derivative at zero). Fields in axis coordinates,
with lab tensor components as always.
-/

open ER Veil Focus Focus.Rows

/-- Cutoff to the inner face. -/
def veil (k : ℝ) (x : Pt) : ℝ :=
  Real.smoothTransition (2 - rad x / (stepSize k)^3)

/-- Regularized radius. -/
def screenScale (k : ℝ) (x : Pt) : ℝ := k⁻¹ * rho (dilate k x)

/-! Data to blend on the screen: slow metric, settings, scale-adjusted phase
correction, and wave amplitude, in axis coordinates. Angle is only needed
for amplitude. -/
namespace Coil

variable (h : Hub) (c : Coil) (k y : ℝ)

def regular (l : BG) : Pt → ℝ := Sheet.eval (stepSize k, y) 0 (c (.bg l))

def blend (l : Front) (θ : ℝ) (x : Pt) : ℝ :=
  veil k x * Sheet.eval (stepSize k, y) θ (c (.front .inner l)) (dilate k x) +
    (1 - veil k x) * Sheet.eval (stepSize k, y) θ (c (.front .outer l)) x

def weight (h : Hub) (k : ℝ) (x : Pt) : ℝ := Face.inner.cut h (dilate k x)

def phase (x : Pt) : ℝ :=
  x 0 + screenScale k x *
    (weight h k x * c.blend k y (.chi .incoming) 0 x +
     (1 - weight h k x) * c.blend k y (.chi .outgoing) 0 x)

/-- Actual blended metric on diamond. -/
def metric : TenF := fun x l =>
  c.regular k y (.bulk l) x +
  c.blend k y (.sing l) 0 x +
  (k⁻¹ / screenScale k x) * c.blend k y (.amp l) (k * c.phase h k y x) x

/-- Input slots at evaluation. -/
def input (x : Pt) : Inp ℝ :=
  let m := c.metric h k y
  Inp.mk (m x) (grad4 (m ∘ h.ax.localize) (h.ax.lab x))
    (hes4 (m ∘ h.ax.localize) (h.ax.lab x))
    (fun l => c.regular k y (.port (.setting l)) x)

/-- Residual, numerator normalization. -/
def residual (x : Pt) : Ten ℝ :=
  let j := c.input h k y x
  j.num - j.den • (fun l => c.regular k y (.port (.drive l)) x)

end Coil

namespace Strand

/-- Where a coefficient can be used in evaluation. -/
def lit (s : Strand) (h : Hub) (k : ℝ) : Set Pt := match s with
  | .bg _ => h.dom
  | .front .outer _ => {x ∈ h.punct | (stepSize k)^3 / 2 < rad x}
  | .front .inner _ => {x ∈ h.cyl | rad x < 3 / stepSize k}

end Strand

namespace Coil

/-- Estimates, supports and smoothness for evaluation, at a single
(possibly hyper) tone. The size bound is designed to control high tails:
after the `a^n` factor, decay like `a^(n/4)` up to subpower losses, each
derivative allowed to cost the frequency in the face's own variables
(a spatial derivative of an inner contribution has an additional cost
from rescaling). -/
structure Slim (h : Hub) (K : Scale) (c : ℋ Coil) (i : ℋ Tone) : Prop where
  slot (s : Strand) : Ev (SlotLaw h c s i)
  smooth (s : Strand) : Ev (COn ⊤ (coef i (c s)) (s.zone h))
  size (s : Strand) (x : ℋ Pt) (_ : Ev (x ∈ s.lit h K.val)) :
    K.g.Sym ⊤ (coef i (c s)) x (fun _ => K.val)
      ((stepSize K.val ^ (-3/4 : ℝ)) ^ i.n)
  sing (l : IdS) (e : ℝ) (_ : h.b < e) (f : Face) :
    Ev (∀ x ∈ f.zone h, coef i (c.sing f l) x ≠ 0 → |x 0 - h.t| ≤ e)
  localized (l : IdS) (e : ℝ) (_ : 0 < e) :
    Ev (∀ x ∈ h.punct, coef i (c.sing .outer l) x ≠ 0 → rad x ≤ e)
  rays (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ x ∈ h.punct, coef i (c.amp .outer l) x ≠ 0 → h.ray e x)
  active (l : IdS) (e : ℝ) (_ : h.b < e) :
    Ev (∀ x ∈ h.cyl, coef i (c.amp .inner l) x ≠ 0 → |x 0 - h.t| ≤ e)

/-- Readiness for evaluation.

* Solve all rows and columns of standard order.
* Also include support, regularity and size bounds for all terms.
* Finite expansions, subpower number of terms.
-/
structure Ready (h : Hub) (K : Scale) (c : ℋ Coil) : Prop where
  spec : Spec h K c Set.univ Set.univ
  slim (i : ℋ Tone) : Slim h K c i
  finite : Ev (∀ l : Strand, Rows.Finite (c l))
  depth (s : Strand) (i : ℋ Tone) (_ : Ev (coef i (c s) ≠ 0)) :
    K.Bd 0 (fun [Cur] => (i.n : ℝ))

end Coil

open scoped Real

/-- Leading plane synthesis at a node, without the overall amplitude.
The input is the incoming amplitude on the vertex sky. -/
def profile (k : ℝ) (z : Tick) (T : Tip) : TenF :=
  fun x l => (∑ i ∈ z.tones, i.cis (k * x 0) *
    Quartic.plane i.k (fun d =>
      Complex.I * (↑(i.k : ℝ) / (2 * π)) * T i.k (X.cons (x 0) d) l)
      (k • X.tail x)).re

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Corner
