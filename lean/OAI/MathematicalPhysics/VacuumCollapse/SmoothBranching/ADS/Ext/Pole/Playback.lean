module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.WZ.Coupon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Print
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Cameo.Film
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Wage

/-!
# Playing a stencil in an ordinary packet

Era application of the pole calculation. Read a transaction marked
on selected lanes of one line, one polarization, in a snapshot.
The relevant responses:

* vacuum and bare inverse-metric responses: extremely small, by
  polynomial annihilation;
* optical gain (optical generating-equation correction): at poses lit
  up for optical sampling, predicts a double-pole model with paid
  coefficient. We give the result directly as an estimate on finite
  divided differences.

Compare bchirp *Angular control by complementary groups*, especially the
yaw/optical displacement stencils, and breact *Removing the normal
derivative*. This calculation is about actual leading coefficients,
not just principal symbols.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix
open Pen

/-! ## Optical sampling site -/

section

variable [Zoom]

/-- Wing, offset, ruling coordinate (including ruling time), and reference
covector for the knots. -/
structure Site where
  e : Bool
  z : K
  a : DSL.Coord K
  ref : K4

variable {s : Staff} (r : Site)

def Site.hit (p : Snap s K) : K4 := (p.wing r.e).hit r.z r.a

def Site.frame (p : Snap s K) : KnotFrame :=
  (p.wing r.e).poseFrame p.nom r.ref r.z r.a

def Site.Γ (p : Snap s K) : Pen.Mat K :=
  (p.wing r.e).screen p.nom 0 r.z r.a

def Site.pol (p : Snap s K) : Pen.Mat K :=
  (p.wing r.e).pol r.z r.a

def Site.pole (p : Snap s K) : Phase :=
  (r.hit p, (r.frame p).send 0)

/-- Basic sitting requirement, including the tile clock shift. -/
structure Site.Posed (l : WZ.Slip s) : Prop where
  face : l.snap.stave.Face r.e r.z r.a
  tile : IntK (l.ct - l.snap.clkT r.e (r.z, r.a, 0))

/-- We seek the pole formula where there is also canvas to spare,
the frame has decent conditioning, and there is access to actual
optics at a disc about the central knot momentum. -/
structure Site.Lit (l : WZ.Slip s) (Ω : Avg.Port) : Prop extends r.Posed l where
  canvas : 1/2 ≤ (l.snap.wing r.e).canvas r.a
  valid : ∃ b, b ≤ l.k.w 0 ∧ (r.frame l.snap).Valid b
  disc : ∀ z ∈ disc (l.k.w 105000) (r.pole l.snap),
    z ∈ Ω ∧ l.snap.glass.χH z = 1

variable [Request] [Design] [Forecast]

def Site.sample (p : Snap s K) (y : Year) (d : Cameo.Framelet) (i : Fin (d.k+1)) : Phase :=
  (r.hit p, Cameo.knot y p.scale (r.frame p) d i)

end

/-! ## Stencil and normalization -/

variable [Request] [Design] [Forecast]

section

variable [Zoom]

abbrev Index (m : Menu) := Fin (Print.samples m)

/-- Stencil abscissa. -/
def node {m : Menu} (i : Index m) : K := i.val + 1

/-- Marked stencil. The stencil weights are in K; the base wage scale
is allowed to have a complex phase factor as well. -/
structure Play (m : Menu) where
  line : Fin (Print.lines m)
  pol : Print.Pols
  weight : Index m → K
  base : KC
  ink : Bool → K × K4 → KC

namespace Play

variable {m : Menu} (t : Play m) (l : WZ.Slip (Print.staff m))

def lane (i : Index m) :=
  Print.lane m l.batch (.optic t.line i t.pol)

/-- Scale applied to the standard ink to issue on this lane, after
accounting for amplitudes at the leaves. Includes optical boost and
displacement factors. -/
def rate (i : Index m) (e : Bool) : KC :=
  t.base * (l.snap.mill.q * l.snap.mill.α : K)^2 * t.weight i /
    ((∏ j, l.drum (t.lane l i) e j false) * Badge.step (Print.staff m).lanes)

/-- Performance at base price $w$. One sign suffices (the other sign
doesn't enter). -/
structure Runs [Press] (w : ℝ) : Prop where
  txn : l.solo = false
  plus : l.neg = false
  venue : l.venue = l.snap.nominal
  lambda : Price 0 l.Λ
  mill : ∃ knobs, l.snap.mill = Print.build m knobs
  price (i) : Price 0 (t.weight i)
  weight_ne (i) : t.weight i ≠ 0
  moment (j : ℕ) : j < Print.stop m → ∑ i, t.weight i * node i ^ j = 0
  base : Price w t.base
  base_ne : t.base ≠ 0
  ink (e) : Price (-l.k.w 1999) (t.ink e)
  lifts (e) : Lifts (t.ink e)
  period (e x) {z z' : K} : IntK (z - z') → t.ink e (z, x) = t.ink e (z', x)
  drum (i e j) : l.drum (t.lane l i) e j false ≠ 0
  write (i e) : l.ink (t.lane l i) e false = t.rate l i e • t.ink e
  blank (j : (Print.staff m).Lane) :
    (Print.staff m).batch j = l.book → (∀ i, j ≠ t.lane l i) → ∀ e, l.ink j e false = 0

def wage (r : Site) (v : K) : KC :=
  let i := t.lane l 0
  Solo.wage l.snap r.e i (Solo.plot i r.z r.a v) false (t.ink r.e)

def wash (r : Site) : KC := Solo.wash (t.wage l r)

variable [Press]

def tvec : Velocity K :=
  (Press.family true).velocities (Print.yaw l.snap.mill.ζ t.line.val)

def wvec : Weights K :=
  algebraMap ℝ K ∘ (Press.family true).wt

def bvec : Cameo.Screen :=
  ∑ j ∈ Press.left, wvec j • t.tvec l j

/-- `Wy`, the polarized double-pole coefficient. -/
def row (r : Site) : K :=
  Wy Press.left (r.Γ l.snap) (r.Γ l.snap)⁻¹ (r.pol l.snap)
    (t.tvec l) wvec (t.bvec l) t.pol

def factor (r : Site) (d : Cameo.Framelet) : K :=
  Cameo.moment node t.weight d.k * Cameo.shape (t.bvec l) d *
    (r.frame l.snap).rho^2 * ((r.Γ l.snap).det⁻¹)^6

def model (r : Site) (d : Cameo.Framelet) : KC :=
  t.base * (t.factor l r d • (t.row l r • t.wash l r))

end Play

end

/-! ## The response estimates -/

variable [Press]

section

variable [Zoom]

/-- A reading with vac and bare estimates and the finite divided
difference formula wherever lit. -/
structure Play.Reading (y : Year) (w : ℝ) (t : Play y.menu)
    {l : WZ.Slip (Print.staff y.menu)} {u : WZ.Coupon l} (v : u.View) (Ω : Avg.Port) : Prop where
  vac : Price (w + y.tol) u.vac
  bare {z} : z ∈ Ω → Price (-l.k.w 100000) z.2 → Price (w + y.tol) (u.bare z)
  knot {r : Site} : r.Lit l Ω → ∀ d i,
    let z := r.sample l.snap y d i
    z ∈ Ω ∧ Price (-l.k.w 100000) z.2 ∧ Score.Q l.venue z = 0
  gain {r : Site} : r.Lit l Ω → ∀ d,
    Price (w + l.k.w 108000)
      (Cameo.film y l.snap.scale (r.frame l.snap) (fun p => v.mean (r.hit l.snap, p)) d -
        t.model l r d)

end

variable [Chief]

class LaneTheory : Prop where
  play [Zoom] (y : Year) {l : WZ.Slip (Print.staff y.menu)}
      {u : WZ.Coupon l} {v : u.View} {Ω : Avg.Port} {t : Play y.menu} {w : ℝ} :
    (∃ a, l.k.w = y.pen a) → u.Good → v.Valid Ω → t.Runs l w → Play.Reading y w t v Ω

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pole
