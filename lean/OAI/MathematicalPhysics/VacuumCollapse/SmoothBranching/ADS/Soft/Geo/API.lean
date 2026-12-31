module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIAlgebraTensors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends

/-!
# API: canonical lift

Compare ADS xlocal. See `Geo.Core` for the prescription.

* `Atlas`: two charts for ESU through the wall.
* `Theory`: lift identities (regularity, equations, Weyl formula,
  trace, symmetries), including for straight pencils.
* `Quantitative`: explicit dependence after weights, jet control, continuity.

Inputs in coordinates (compact metric); the phase and all action fields
are in ESU frame components. Using `s.showP x` (`s : Skin`, `x ∈ s.dom`)
for the evaluation point is usually convenient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

/-! ## Atlas -/

namespace Skin
variable (s : Skin)

/-- Spatial inversion in either chart. -/
def twist (x : V 4) : V 4 := tx (x 0) (-sp x)

def twisted (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  pull (g (twist x)) (-eta 4)

/-- From s-coordinates to t-coordinates. -/
def change (t : Skin) (x : V 4) : V 4 := t.back (s.showP x)

/-- Metric in s-coordinates given one in t-coordinates. -/
def read (t : Skin) (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  pull (g (s.change t x)) (jacmat (s.change t) x)

/-- A representative modulo time shifts. -/
def foot (x : V 4) : V 4 := tx 0 (sp x)

/-- For uniform estimates drop a southern cap. -/
def stripe : Set (V 4) := {x | x ∈ s.dom ∧ -(3/5 : ℝ) ≤ s.z x}

/-- Package of conversion identities at a point. -/
structure ChartAt (s : Skin) (x : V 4) (p : ESU) : Prop where
  mem : x ∈ s.dom
  off : ESU.z p ≠ -1
  time : x 0 = p.1
  z : s.z x = ESU.z p
  showP : s.showP x = p
  back : s.back p = x
  show_cd : CdAt (flat 4) ESU ∞ s.showP x
  back_cd : CdAt ESU (flat 4) ∞ s.back p
  coord_cm : CmAt ESU ∞ s.toCoord p
  jac_cd : ContDiffAt ℝ ∞ s.jac x
  coord_det : (s.toCoord p).det ≠ 0
  jac_eq_inv : s.jac x = (s.toCoord p)⁻¹
  jac_eq : s.jac x = ESU.coframe p * SmoothBranching.jac (flat 4) ESU s.showP x
  bg : s.bg x = pull ESU.eta (s.jac x)
  twisted : s.showP (twist x) = ESU.inversion p
end Skin

class Atlas : Prop where
  source (s : Skin) : s.chart.source = {p | ESU.z p ≠ -1}
  target (s : Skin) : s.chart.target = s.dom
  open_dom (s : Skin) : IsOpen s.dom
  at_showP (s : Skin) {x} (hx : x ∈ s.dom) : s.ChartAt x (s.showP x)
  at_back (s : Skin) {p} (hp : ESU.z p ≠ -1) : s.ChartAt (s.back p) p
  twist_mem (s : Skin) (x) : Skin.twist x ∈ s.dom ↔ x ∈ s.dom
  twisted_bg (s : Skin) : Skin.twisted s.bg = s.bg
  cd_z (s : Skin) : ContDiff ℝ ∞ s.z
  cd_bg (s : Skin) : ContDiff ℝ ∞ s.bg
  dz_ne (s : Skin) {x} (hx : x ∈ s.dom) (hz : s.z x = 0) : fderiv ℝ s.z x ≠ 0
  framed_bg (s : Skin) {p} (hp : ESU.z p ≠ -1) : s.framed s.bg p = ESU.eta
  framed_read (s t : Skin) (g) {p} (hp : ESU.z p ≠ -1) :
    s.framed (s.read t g) p = t.framed g p
  compact (s : Skin) : IsCompact (Skin.foot '' s.stripe)
  foot_mem (s : Skin) {x} (hx : x ∈ s.dom) : Skin.foot x ∈ s.dom
  foot_jac (s : Skin) {x} (hx : x ∈ s.dom) : s.jac (Skin.foot x) = s.jac x
  foot_bg (s : Skin) (x) : s.bg (Skin.foot x) = s.bg x
  foot_z (s : Skin) (x) : s.z (Skin.foot x) = s.z x
  shift_showP (s : Skin) {x} (hx : x ∈ s.dom) (t : ℝ) :
    s.showP (x + tx t 0) = ((s.showP x).1 + t, (s.showP x).2)
  ed_le_jnorm (s : Skin) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (w : List (Fin 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ESU → E} {x}, x ∈ s.stripe →
      CmAt ESU ∞ f (s.showP x) →
      ‖Ederivs w f (s.showP x)‖ ≤ C * jnorm w.length (f ∘ s.showP) x
  jnorm_le_ed (s : Skin) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ESU → E} {x} {B : ℝ}, x ∈ s.stripe →
      CmAt ESU ∞ f (s.showP x) →
      (∀ w : List (Fin 4), w.length ≤ k → ‖Ederivs w f (s.showP x)‖ ≤ B) →
      jnorm k (f ∘ s.showP) x ≤ C * B

namespace Skin
export Atlas (source target open_dom at_showP at_back twist_mem cd_z cd_bg dz_ne framed_bg
  framed_read compact foot_mem foot_jac foot_bg foot_z shift_showP ed_le_jnorm jnorm_le_ed
  twisted_bg)

/-! ## Lift identity ingredients -/

variable (s : Skin)

/-- Finite-order variant of `Fits`; persists to a neighborhood. -/
structure Seat (s : Skin) (g r : V 4 → Mat 4 4) (x : V 4) : Prop where
  mem : x ∈ s.dom
  smooth : ContDiffAt ℝ 10 g x
  resid : ContDiffAt ℝ 10 r x
  near : s.Near x (g x)
  symm : ∀ᶠ y in 𝓝 x, 0 ≤ s.z y → (g y).IsSymm
  euler : ∀ᶠ y in 𝓝 x, 0 < s.z y → s.Euler g r y

/-- Agreement of compact induced metrics. -/
def matchWall (x : V 4) (g h : Mat 4 4) : Prop :=
  ∀ v w, fderiv ℝ s.z x v = 0 → fderiv ℝ s.z x w = 0 → bil g v w = bil h v w

/-- Solder matrix determined by a coordinate metric. -/
def solderAt (x : V 4) (g : Mat 4 4) : Mat 4 4 :=
  Recipe.coframeAt (s.showP x) (pull g (s.toCoord (s.showP x)))

/-- Numerator for the scale slot. -/
def scaleAt (x : V 4) (g : Mat 4 4) : Frm ℝ :=
  Recipe.scaleNum (Recipe.normal (s.showP x)) (s.solderAt x g)

open Cartan in
/-- Residual in frame components given the defect in coordinates.
Computed via the Cartan current, using the coframe in coordinates and then
pulling the current three-form back to the frame. -/
def sourceAt (x : V 4) (g r : Mat 4 4) : Res :=
  let e := s.solderAt x g * s.jac x
  let y := pull₃ (s.toCoord (s.showP x)) (current e (reverseTr (pull ESU.eta e) r))
  (0, 0, -gSource (ESU.I₀ (s.showP x)) y, hTarget (s.z x) y)

open Cartan in
/-- Schouten contribution to the rescaled curvature. -/
def correction (g r : Mat 4 4) : T4 4 :=
  kulkarni g (r - (metricTrace g r / 6) • g)

/-- Pointwise output of the canonical lift at `p = s.showP x`.
The compact metric is read on the physical side (or anywhere the input
value is symmetric). Residual, curvature identity, and Weyl formula
are given on the physical side through the wall. -/
structure Output (s : Skin) (g r : V 4 → Mat 4 4) (x : V 4) (p : ESU) : Prop where
  cd : CmAt ESU 3 (s.rep g) p
  good : (s.rep g p).Good p
  c_zero : (s.rep g p).c = 0
  det : (s.rep g p).solder.det ≠ 0
  solder : (s.rep g p).solder = s.solderAt x (g x)
  lam (i : Fin 4) : s.z x * ((s.rep g p).a i).lam = s.scaleAt x (g x) i
  metric_symm (hg : (g x).IsSymm) : (s.rep g p).metric = s.framed g p
  metric (hz : 0 ≤ s.z x) : (s.rep g p).metric = s.framed g p
  residual_eq (hz : 0 ≤ s.z x) : residual (s.rep g) p = s.sourceAt x (g x) (r x)
  curvature_eq (hz : 0 ≤ s.z x) :
    curvature (s.rep g) p = map₂ (insertJ (ESU.I₀ p)) (s.rep g p).F
  weyl (hz : 0 ≤ s.z x) :
    s.z x • lowerR ((s.rep g p).solder * s.jac x) (pull₂ (s.jac x) (s.rep g p).F) =
    Coord.weyl g x + (s.z x ^ 2 / 2) • correction (g x) (r x)

theorem Fits.seat {s : Skin} {g r : V 4 → Mat 4 4} {x} (h : s.Fits g r x) :
    s.Seat g r x :=
  ⟨h.mem, h.smooth.of_le (by decide), h.resid.of_le (by decide), h.near, h.symm, h.euler⟩

end Skin

/-! ## Lift theory -/

open Skin in
class Theory : Prop where
  near_bg (s : Skin) {x} (hx : x ∈ s.dom) : s.Near x (s.bg x)
  near_open {s : Skin} {x} {g} (hg : s.Near x g) (hx : x ∈ s.dom) :
    ∀ᶠ q in 𝓝 (x, g), s.Near q.1 q.2
  seat_open {s : Skin} {g r x} (h : s.Seat g r x) : ∀ᶠ y in 𝓝 x, s.Seat g r y
  fits_bg (s : Skin) {x} (hx : x ∈ s.dom) : s.Fits s.bg 0 x
  rep_bg (s : Skin) {x} (hx : x ∈ s.dom) : s.rep s.bg (s.showP x) = 0
  source_linear (s : Skin) (x g) : IsLinearMap ℝ (s.sourceAt x g)
  lift_congr {g h : ESU → Mat 4 4} {p : ESU} (he : g =ᶠ[𝓝 p] h) :
    lift g p = lift h p
  rep_congr {s : Skin} {x} (hx : x ∈ s.dom) {g h} (he : g =ᶠ[𝓝 x] h) :
    s.rep g (s.showP x) = s.rep h (s.showP x)
  output {s : Skin} {g r x} (h : s.Seat g r x) : s.Output g r x (s.showP x)
  cmAt_rep {s : Skin} {g r x} (h : s.Fits g r x) : CmAt ESU ∞ (s.rep g) (s.showP x)
  wall {s : Skin} {g r g' r' x} (h : s.Seat g r x) (h' : s.Seat g' r' x)
      (hz : s.z x = 0) (he : ∀ᶠ y in 𝓝 x, s.z y = 0 → s.matchWall y (g y) (g' y)) :
    let p := s.showP x
    Edge p (s.rep g p - s.rep g' p) ∧
    pull₂ (tangent p) (curvature (s.rep g) p) = pull₂ (tangent p) (curvature (s.rep g') p)
  derives {s : Skin} {g v r x} (h : s.Pencil g v r x) :
    HasDerivAt (fun t : ℝ => s.rep (g + t • v) (s.showP x)) (s.lin g v (s.showP x)) 0
  seat_var {s : Skin} {g v r x} (h : s.Pencil g v r x) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), s.Seat (g + q.1 • v) (r q.1) q.2
  cmAt_lin {s : Skin} {g v r x} (h : s.Pencil g v r x) : CmAt ESU ∞ (s.lin g v) (s.showP x)
  cmAt_var {s : Skin} {g v r x} (h : s.Pencil g v r x) :
    CmAt (line ×ᵐ ESU) ∞ (fun q => s.rep (g + q.1 • v) q.2) (0, s.showP x)
  solderVar_eq {s : Skin} {g v r x} (h : s.Pencil g v r x) (hz : 0 ≤ s.z x) :
    let p := s.showP x
    solderVar (s.rep g p).solder (legPart (s.lin g v p).a) = s.framed v p
  /-- Linearized Weyl relation for a vacuum variation of the empty metric. -/
  derives_weyl {s : Skin} {v r x} (h : s.Pencil s.bg v r x)
      (hz : 0 ≤ s.z x) (hr : r 0 x = 0) (hr' : HasDerivAt (fun t => r t x) 0 0) :
    HasDerivAt (fun t : ℝ => Coord.weyl (s.bg + t • v) x)
      (s.z x • lowerR (s.jac x) (pull₂ (s.jac x) (s.lin s.bg v (s.showP x)).F)) 0

  variation {s : Skin} {g v r x} (h : s.Pencil g v r x) (hz : 0 ≤ s.z x)
      (hw : ∀ᶠ y in 𝓝 x, s.z y = 0 → v y = 0) :
    Variation (s.rep g) (fun t => s.rep (g + t • v)) (s.lin g v) (s.showP x)
      (deriv (fun t => s.sourceAt x (g x + t • v x) (r t x)) 0)
  variation_free {s : Skin} {v r x} (h : s.Pencil s.bg v r x) (hz : 0 ≤ s.z x)
      (hw : ∀ᶠ y in 𝓝 x, s.z y = 0 → v y = 0)
      (hr : r 0 x = 0) (hr' : HasDerivAt (fun t => r t x) 0 0) :
    Variation 0 (fun t => s.rep (s.bg + t • v)) (s.lin s.bg v) (s.showP x) 0

  /- Inversion (also assume the smallness on the reflected side). -/
  seat_twisted {s : Skin} {g r x} (h : s.Seat g r (twist x))
      (hn : s.Near x (twisted g x)) :
    s.Seat (twisted g) (twisted r) x
  fits_twisted {s : Skin} {g r x} (h : s.Fits g r (twist x))
      (hn : s.Near x (twisted g x)) :
    s.Fits (twisted g) (twisted r) x
  rep_twisted {s : Skin} {g r x} (h : s.Seat g r (twist x))
      (hn : s.Near x (twisted g x)) :
    s.rep (twisted g) (s.showP x) = pullPhase .inversion (s.rep g) (s.showP x)
  pencil_twisted {s : Skin} {g v r x} (h : s.Pencil g v r (twist x))
      (hn : s.Near x (twisted g x)) :
    s.Pencil (twisted g) (twisted v) (fun t => twisted (r t)) x
  lin_twisted {s : Skin} {g v r x} (h : s.Pencil g v r (twist x))
      (hn : s.Near x (twisted g x)) :
    s.lin (twisted g) (twisted v) (s.showP x) = pullPhase .inversion (s.lin g v) (s.showP x)

  /- Coordinate change -/
  rep_read (s t : Skin) (g) {p} (hp : ESU.z p ≠ -1) :
    s.rep (s.read t g) p = t.rep g p
  lin_read (s t : Skin) (g v) {p} (hp : ESU.z p ≠ -1) :
    s.lin (s.read t g) (s.read t v) p = t.lin g v p
  fits_read (s t : Skin) {x} (hx : x ∈ s.dom) {g r} (h : t.Fits g r (s.change t x)) :
    s.Fits (s.read t g) (s.read t r) x
  pencil_read (s t : Skin) {x} (hx : x ∈ s.dom) {g v r} (h : t.Pencil g v r (s.change t x)) :
    s.Pencil (s.read t g) (s.read t v) (fun c => s.read t (r c)) x

namespace Skin
export Theory (near_bg near_open fits_bg rep_bg source_linear rep_congr rep_read lin_read
  fits_read pencil_read)
namespace Seat
export Theory (seat_open output wall seat_twisted rep_twisted)
end Seat
namespace Fits
export Theory (cmAt_rep fits_twisted)
end Fits
namespace Pencil
export Theory (derives seat_var cmAt_lin cmAt_var solderVar_eq derives_weyl variation variation_free
  pencil_twisted lin_twisted)
end Pencil

theorem Seat.residual_zero [Theory] {s : Skin} {g r x} (h : s.Seat g r x)
    (hz : 0 ≤ s.z x) (hr : r x = 0) :
    residual (s.rep g) (s.showP x) = 0 := by
  rw [h.output.residual_eq hz, hr, (s.source_linear x (g x)).map_zero]

theorem Fits.output [Theory] {s : Skin} {g r x} (h : s.Fits g r x) :
    s.Output g r x (s.showP x) :=
  h.seat.output

/-! ## Quantitative formulas

- Every formula can be evaluated with the clock set to zero (input `foot x`).
- Solder, weighted scale and residual source need only the undifferentiated metric.
- Connection drop times z² is affine in the metric derivative.
- Whole phase times z³ is smooth in second metric jets.
- Linearization uses ordinary linearization of this last formula.

These are **pointwise identities**, valid on both sides under the local
`Seat` hypothesis, which is open. They are intended for estimating
differences, derivatives etc., followed by quantitative division by z³
where applicable.
-/

abbrev Grad := V 4 →L[ℝ] Mat 4 4

abbrev J2 := Mat 4 4 × Grad × (V 4 →L[ℝ] Grad)

def jet (g : V 4 → Mat 4 4) (x : V 4) : J2 :=
  (g x, fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)

structure Forms (s : Skin) where
  conn0 : V 4 × Mat 4 4 → Frm TAlg
  connD : V 4 × Mat 4 4 → (Grad →L[ℝ] Frm TAlg)
  phase : V 4 × J2 → Phase
  cd_conn0 {x g} : x ∈ s.dom → s.Near x g → ContDiffAt ℝ ∞ conn0 (x, g)
  cd_connD {x g} : x ∈ s.dom → s.Near x g → ContDiffAt ℝ ∞ connD (x, g)
  cd_phase {x j} : x ∈ s.dom → s.Near x j.1 → ContDiffAt ℝ ∞ phase (x, j)
  conn_eq {g r x} (h : s.Seat g r x) :
    s.z x ^ 2 • (s.rep g (s.showP x)).a =
    conn0 (foot x, g x) + connD (foot x, g x) (fderiv ℝ g x)
  phase_eq {g r x} (h : s.Seat g r x) :
    s.z x ^ 3 • s.rep g (s.showP x) = phase (foot x, jet g x)
  lin_eq {g v r x} (h : s.Pencil g v r x) : ∀ᶠ y in 𝓝 x,
    s.z y ^ 3 • s.lin g v (s.showP y) =
    fderiv ℝ phase (foot y, jet g y) (0, jet v y)

/-! ## Quantitative estimates -/

/-- Points needed for wall division estimates:
point itself; and if close to wall, the entire thinner belt out
to wall (at the same time coordinate). -/
def checks (s : Skin) (x : V 4) : Set (V 4) :=
  {y | y = x ∨ |s.z x| < 1/10 ∧
       y ∈ s.dom ∧ y 0 = x 0 ∧ s.z y ∈ uIcc (s.z x) 0}

/-- Lift (output still in frame components) parametrized by chart. -/
def repIn (s : Skin) (g : V 4 → Mat 4 4) := s.rep g ∘ s.showP

def linIn (s : Skin) (g v : V 4 → Mat 4 4) := s.lin g v ∘ s.showP

/-- Near-empty bound and admissibility on the check set. -/
def Small (s : Skin) (k : ℕ) (δ : ℝ) (g : V 4 → Mat 4 4) (x : V 4) : Prop :=
  ∀ y ∈ s.checks x, (∃ r, s.Fits g r y) ∧ jnorm (k+5) (g - s.bg) y ≤ δ

/-- Quantitative lift bounds around empty. -/
structure Costs (s : Skin) (k : ℕ) (δ C : ℝ) : Prop where
  rep {x g B} (hx : x ∈ s.stripe) (hg : s.Small k δ g x)
      (hb : ∀ y ∈ s.checks x, jnorm (k+5) (g - s.bg) y ≤ B) :
    jnorm k (s.repIn g) x ≤ C * B
  sub {x g g' B} (hx : x ∈ s.stripe) (hg : s.Small k δ g x) (hg' : s.Small k δ g' x)
      (hb : ∀ y ∈ s.checks x, jnorm (k+5) (g - g') y ≤ B) :
    jnorm k (s.repIn g - s.repIn g') x ≤ C * B
  lin {x g v B} (hx : x ∈ s.stripe) (hg : s.Small k δ g x)
      (hp : ∀ y ∈ s.checks x, ∃ r, s.Pencil g v r y)
      (hb : ∀ y ∈ s.checks x, jnorm (k+5) v y ≤ B) :
    jnorm k (s.linIn g v) x ≤ C * B
  remainder {x g g' v B} (hx : x ∈ s.stripe)
      (hg : s.Small k δ g x) (hg' : s.Small k δ g' x)
      (hp : ∀ y ∈ s.checks x, ∃ r, s.Pencil s.bg v r y)
      (hb : ∀ y ∈ s.checks x, jnorm (k+5) (g - g' - v) y +
        jnorm (k+5) v y * (jnorm (k+5) (g - s.bg) y + jnorm (k+5) (g' - s.bg) y) ≤ B) :
    jnorm k (s.repIn g - s.repIn g' - s.linIn s.bg v) x ≤ C * B
  remainder_pair {x g g' v v' B} (hx : x ∈ s.stripe)
      (hg : s.Small k δ g x) (hg' : s.Small k δ g' x)
      (hp : ∀ y ∈ s.checks x, ∃ r, s.Pencil s.bg v r y)
      (hp' : ∀ y ∈ s.checks x, ∃ r, s.Pencil s.bg v' r y)
      (hb : ∀ y ∈ s.checks x, jnorm (k+5) (g - g' - (v - v')) y +
        jnorm (k+5) (v - v') y * (jnorm (k+5) (g - s.bg) y + jnorm (k+5) (g' - s.bg) y) ≤ B) :
    jnorm k (s.repIn g - s.repIn g' - (s.linIn s.bg v - s.linIn s.bg v')) x ≤ C * B

end Skin

open Skin in
class Quantitative : Prop where
  cd_solder (s : Skin) {x g} (hx : x ∈ s.dom) (hg : s.Near x g) :
    ContDiffAt ℝ ∞ (Function.uncurry s.solderAt) (x, g)
  cd_scale (s : Skin) {x g} (hx : x ∈ s.dom) (hg : s.Near x g) :
    ContDiffAt ℝ ∞ (Function.uncurry s.scaleAt) (x, g)
  cd_source (s : Skin) {x g} (hx : x ∈ s.dom) (hg : s.Near x g) (r) :
    ContDiffAt ℝ ∞ (fun q => s.sourceAt q.1 q.2.1 q.2.2) (x, g, r)
  stationary (s : Skin) {x} (hx : x ∈ s.dom) :
    s.Near (foot x) = s.Near x ∧
    s.solderAt (foot x) = s.solderAt x ∧
    s.scaleAt (foot x) = s.scaleAt x ∧
    s.sourceAt (foot x) = s.sourceAt x
  near_uniform (s : Skin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x g}, x ∈ s.stripe → ‖g - s.bg x‖ ≤ δ → s.Near x g
  forms (s : Skin) : Nonempty (Forms s)
  linear (s : Skin) {E : Type} [AddCommGroup E] [Module ℝ E] {g x}
      {v : E → V 4 → Mat 4 4} (hp : ∀ a, ∃ r, s.Pencil g (v a) r x)
      (hv : IsLinearMap ℝ v) :
    IsLinearMap ℝ (fun a => s.lin g (v a) (s.showP x))

  tends {ι : Type} {l : Filter ι} {s : Skin} {x g₀ r₀} {g : ι → V 4 → Mat 4 4}
      (h₀ : s.Fits g₀ r₀ x) (ht : TendsCAt ∞ l g g₀ x)
      (h : ∀ᶠ q in l ×ˢ 𝓝 x, 0 ≤ s.z q.2 → ∃ r, s.Seat (g q.1) r q.2) :
    TendsCAt ∞ l (fun i => s.repIn (g i)) (s.repIn g₀) x

  costs (s : Skin) (k : ℕ) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ s.Costs k δ C

  /-- General estimate to cancel powers of z. -/
  unweight (s : Skin) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (k n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : V 4 → E} {x B}, x ∈ s.stripe →
      (∀ y ∈ s.checks x, ContDiffAt ℝ ∞ f y) →
      (∀ y ∈ s.checks x, jnorm (k+n) (fun q => s.z q ^ n • f q) y ≤ B) →
      jnorm k f x ≤ C * B

namespace Skin
export Quantitative (cd_solder cd_scale cd_source stationary near_uniform forms linear costs
  unweight)
end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
