module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Flights
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Glider connector calibration engine

We use the stationarity, retiming and rotation guarantees of glider
flights (ADS rgeo). Here we

* develop the torque diagram pricing rules;
* read off calibration and invariants at the shots;
* derive sharp stability (via a cheaper auxiliary nomination
  on through-regions).

Besides generic helpers for Jacobi torque diagrams, we use the
following internal language constructed from a single table:

* `Scene` for the stationary data and table;
* `SetUp` to shoot (even before calibration); `Calm` for a shot
  at which we are still in the quiet tube;
* `Parallel` for two close readings through this tube, `Drive` for
  a path;
* `Rated` given also inputs to the torque calculations;
* `Book` for applying the estimates to a concrete lens shot.

Notice that this requires no specific template for the strips
or the other lens parameters. We instantiate it in the connector
geometry with oscillatory painting, and use that close movements
of label depth relative to the (potentially very small) strip
width force analytic tilts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open scoped KSolve
open Ultra Set ZoomCalc DSL Geod
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise T.Glide.Swift

/-!
## Tile gradient despite rapid speed modulation

On the launches here, a scaled tile gradient is quite close to
the central launch covector; more precisely, its error is `ε dt`
in launch coordinates. After transporting along the rays, that gradient
becomes the central momentum plus `ε` times the transported `dt`.
But the latter transport is particularly easy: to compute it we can
switch to a different clock on the rays, the unmodulated one. This gives
sharp error bounds despite large derivatives with respect to the labels
in the modulated pencil.
-/

section

variable [Zoom] {d u : Guide K} {w w' : Scale} {h h' : ℝ} {a : Coord K}

theorem jac_col (i j : Fin 4) :
    d.jac a i j = difZ d.Z a (Wing.unit j) i := by
  induction j using Fin.lastCases with
  | last =>
    simp only [Guide.jac, basis4, Matrix.of_apply, pack, Fin.snoc_last]
    rw [show Wing.unit (Fin.last 3) = (0, 1) from
      Prod.ext (funext fun l => ite_eq_right l.castSucc_ne_last) rfl]
    rfl
  | cast j =>
    simp only [Guide.jac, basis4, Matrix.of_apply, pack, Fin.snoc_castSucc]
    rw [show Wing.unit j.castSucc = (Pi.single j 1, 0) from
      Prod.ext (funext fun l => by simp [Wing.unit, Pi.single_apply])
        (ite_eq_right j.castSucc_ne_last.symm)]

theorem jac_dot (j : Fin 4) (y : K4) :
    ((d.jac a)ᵀ *ᵥ y) j = y ⬝ᵥ difZ d.Z a (Wing.unit j) := by
  rw [dotProduct_comm]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, jac_col]

variable [Geod.Theory]

theorem hol_ride (hd : d.Ready h w a) : HolAt d.ride a := by
  have q : HolAt (fun b => d.ride b - (d.Z a, 0)) a := hd.ride_fair.holAt.fst
  simpa only [sub_add_cancel] using q.add (.const (d.Z a, 0))

theorem hol_Z (hd : d.Ready h w a) : HolAt d.Z a :=
  (hol_ride hd).fst

variable [ArcTheory]

theorem gradient {ψ : Coord K → Coord K} {tile : Launch K → K} {k p z t : K}
    (hd : d.Ready h w a) (hu : u.Ready h' w' (ψ a))
    (hdj : (d.jac a).det ≠ 0) (huj : (u.jac (ψ a)).det ≠ 0)
    (hp : HolAt ψ a) (hf : ∀ b, (ψ b).1 = b.1)
    (he : d.Z =ᶠ[nhdsZ a] (fun b => u.Z (ψ b)))
    (hk : ∀ v, k * difZ tile a.1 v = p * (d.j a.1 ⬝ᵥ v) + z * v 0 + t * v 1) :
    k • (((d.jac a)⁻¹)ᵀ *ᵥ (fun j => difZ tile a.1 (Wing.unit j).1)) =
      p • (d.ride a).2 + z • (u.jac (ψ a))⁻¹ 0 + t • (u.jac (ψ a))⁻¹ 1 := by
  have m (i : Fin 3) (v : Coord K) :
      (u.jac (ψ a))⁻¹ i.castSucc ⬝ᵥ difZ d.Z a v = v.1 i := by
    rw [difZ_congr he, (hol_Z hu).difZ_comp hp]
    change (u.toChart (ψ a) _).1 i = _
    rw [(hu.toChart huj).1 _, ← hp.difZ_fst]
    simp only [hf]
    rw [HolAt.id.difZ_fst, difZ_id]
  have e :
      k • (fun j => difZ tile a.1 (Wing.unit j).1) =
        (d.jac a)ᵀ *ᵥ (p • (d.ride a).2 + z • (u.jac (ψ a))⁻¹ 0 + t • (u.jac (ψ a))⁻¹ 1) := by
    funext j
    rw [jac_dot, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, hd.ride_pull]
    rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, m,
      show (1 : Fin 4) = (1 : Fin 3).castSucc from rfl, m]
    exact hk _
  rw [← Matrix.mulVec_smul, e, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hdj.isUnit, Matrix.transpose_one, Matrix.one_mulVec]

theorem heading (hd : d.Ready h w a) : d.heading a = Geod.vel d.g (d.ride a) := by
  change difZ (fun z => (d.ride z).1) a _ = _
  rw [(hol_ride hd).difZ_fst, hd.ride_time]; rfl

theorem retimed_heading {b : Coord K} {k : K}
    (hd : d.Ready h w a) (hu : u.Ready h' w' b)
    (hg : d.g = u.g) (hp : d.Z a = u.Z b) (hm : (d.ride a).2 = k • (u.ride b).2) :
    d.heading a = k • u.heading b := by
  unfold Guide.Z at hp
  rw [heading hd, heading hu, Geod.vel, hp, hm, Matrix.mulVec_smul, ← smul_neg, hg]
  rfl

end

/-!
## Reading a torque diagram

In the glider pencil it is particularly useful to know explicit
formulas for tile-gradient square and leaf separation. The second
leaf-column correction (`kappa`) is zero, and the change of columns
made for calibrating the chirp sends the second axis onto the first
of the torque diagram.

Here we package the fields which determine all those observables up
to some scalars (e.g. `Shaft.tv`, which can have a quite different
scale). Cf. ADS rgeo: the Jacobi fields varying the angular label
are distinguished relative to longitudinal columns (Killing
columns in the exactly stationary case). The proof uses the shaft
identities which are robust to the varying modulation between
ruling segments.
-/

section
open scoped ZoomCalc.KRing

variable [Zoom]
open Lens (Shot)

structure Diagram where
  lo : Mat2 K
  D : Mat2 K
  twist : K
  b : K
  G : Mat2 K
  G' : Mat2 K

def diagram (D : Mat2 K) (x : Shaft) (s : K) : Diagram :=
  ⟨x.lo, D, x.twist, x.b s, x.G s, difZ x.G s 1⟩

namespace Diagram
variable (d : Diagram)

def H : Mat2 K := d.lo⁻¹ * d.D

def gamma : Mat2 K := mix d.lo⁻¹ d.G

def gamma' : Mat2 K := mix d.lo⁻¹ d.G'

def F : Mat2 K := mix d.H d.G

def F' : Mat2 K := mix d.H d.G'

def torque : K := Chirp.numerator d.F d.F'

def shear : K := Chirp.shear d.F

def shape : K := d.b ^ 2 * d.G 0 0 / d.G.det

def gap : K := d.b ^ 2 * d.twist ^ 2 * d.G 1 1 / d.G.det / 2

def charge (Q : K) : K := Q * d.F 0 0 / d.F.det / 2

def tilt (P : K) : K := P * d.shear

def rate (P : K) : K := P * d.torque / d.F 0 0 ^ 2

def gain (Q P : K) : K := d.charge Q / d.rate P

theorem lo_H (h : d.lo.det ≠ 0) : d.lo * d.H = d.D := by
  rw [H, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h.isUnit, one_mul]

theorem det_F : d.F.det = d.H.det ^ 2 * d.G.det := by
  simp only [F, mix, Matrix.det_mul, Matrix.det_transpose]
  kring

theorem det_gamma : d.gamma.det = d.G.det / d.lo.det ^ 2 := by
  simp only [gamma, mix, Matrix.det_mul, Matrix.det_transpose, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv]
  kring

theorem symm_F (h : d.G.IsSymm) : d.F.IsSymm := by
  simp only [F, mix, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, h.eq,
    Matrix.mul_assoc]

theorem diag_prod {A : Mat2 K} (h : A.IsSymm) : A.det ≤ A 0 0 * A 1 1 := by
  rw [Matrix.det_fin_two, h.apply 0 1]
  exact sub_le_self _ (mul_self_nonneg _)

theorem diag_F (h : d.lo.det ≠ 0) (hc : d.D.col 1 = d.lo.col 0) :
    d.F 1 1 = d.G 0 0 := by
  have m : d.H *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
    rw [H, ← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hc,
      ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ h.isUnit, Matrix.one_mulVec]
  calc d.F 1 1
    _ = Pi.single 1 1 ⬝ᵥ (d.F *ᵥ Pi.single 1 1) := by
        rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
    _ = d.G 0 0 := by
        rw [F, mix, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, m, single_dotProduct, one_mul,
          Matrix.mulVec_single_one]
        rfl

end Diagram

variable [Geod.Theory] [LensTheory] {x : Shaft} {s : K} {h : ℝ} {w : Scale}

omit [Geod.Theory] [LensTheory] in
private theorem gram_00 (g : Mat4 K) (a b c : K4) :
    gram g a b 0 0 = gram g a c 0 0 := by
  -- Avoid defeq comparing Gram expressions (costly under private import).
  have step (w x y z : K) : !![w, x; y, z] 0 0 = w := rfl
  unfold gram
  exact (step ..).trans (step ..).symm

theorem diagram_norm (r : x.Ready h w s)
    (hj : (x.jac s).det ≠ 0) (hb : x.b s ≠ 0) (D : Mat2 K) :
    Geod.bil (x.g s)⁻¹ (x.grad s) (x.grad s) = x.tv ^ 2 * (diagram D x s).shape := by
  have C0 : x.C s 0 0 = x.G s 0 0 := gram_00 ..
  have Cd : (x.G s).det = x.b s ^ 2 * (x.C s).det := by
    have a : (x.change s).det = x.b s := by simp [Shaft.change, Matrix.det_fin_two]
    rw [(r.law hj).gram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, a]
    kring
  simp only [Diagram.shape, diagram]
  rw [r.volume.norm hj, C0, Cd]
  kring +merge [hb]

omit [Geod.Theory] in
theorem diagram_sep {o : Shot K} (r : x.Ready h w s) (m : x.Marked h o s)
    (hj : (x.jac s).det ≠ 0) (hb : x.b s ≠ 0) (hk : x.kappa = 0) (D : Mat2 K) :
    o.separation (x.ℓ, s) = (diagram D x s).gap / x.tv ^ 2 := by
  rw [Lens.Shot.separation, m.token.facts.mismatch, m.token.g]

  have e : o.chart.pos (x.ℓ, s) = x.d.Z (x.ℓ, s) := (mem_nhdsZ.mp m.token.pos).mem
  rw [e]
  change Geod.bil (x.g s) (x.M s) (x.M s) / 2 = _
  rw [r.separation hj hb]
  simp [Shaft.gap, hk, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Diagram.gap, diagram]
  kring +merge

end

section

variable [Zoom] {p q : ℝ} {a : Mat2 K}

theorem price_inverse (h : Price p a) (l : Low q a.det) :
    Price (p - q) a⁻¹ := (h.matrix_invZ l).mono (by rw [Fintype.card_fin]; price [])

variable {w u v : ℝ} {Q P : K}

theorem price_q {D : Mat2 K} (h : Price (-w) D) (l : Low w D.det) (q : Price u Q) :
    Price (u - 4 * w) (Chirp.q D Q) := by
  rw [Chirp.q, mix]
  zprice [q, price_inverse h l]

theorem price_p {D : Mat2 K} (h : Price (-w) D) (l : Low w D.det) (q : Price u Q) (p : Price v P) :
    Price (u + v - 4 * w) (Chirp.p D Q P) := by
  rw [Chirp.p, mix]
  zprice [q, p, price_inverse h l]

end

/-!
## Costs of a stationary flight

A few shortcuts for pricing the scales in the connector geometry.
`Ground` records the consequences of geometric readiness we'll
use throughout.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block] [Zoom] {h : Hall K} {dw : ℝ}

/-- Allowance for diagram entries. -/
abbrev inkCost (dw : ℝ) := dw * s 604

/-- Width for a stationary shot. -/
abbrev fareCost (dw : ℝ) := 100 * (dw * s 619)

/-- A generous allowance for coarse continuity estimates. -/
abbrev overhead (dw : ℝ) := dw * s 620

structure Ground (h : Hall K) (dw : ℝ) : Prop where
  dial : 0 < h.d ∧ h.d ≤ 0.5
  weight : 0 ≤ dw
  exact_d : ExactPrice dw h.d
  regular : h.ann.Regular (dw * s 602)
  coarse : h.ann.Coarse (h.d ^ s 600)⁻¹
  orient : h.ann.orient = -1

namespace Ground

theorem of_station [Forecast] [T.Ridge] [Loop] [Cap] {b : ℝ}
    (c : Station h dw b) (d : h.d ≤ 0.5) : Ground h dw := by
  obtain ⟨g, r, w, v, step, _, w', a⟩ := c.data
  have pos := v.pos 1
  have ex := v.exactPrice 1
  rw [mul_one] at ex
  rw [step] at pos ex
  refine ⟨⟨pos, d⟩, v.weight, ex, a.regular.mono w', ?_, by simpa using a.position.orient⟩

  have u (n : ℕ) : g.pow n = h.d ^ n := by
    induction n with
    | zero => simp [v.zero]
    | succ n ih => rw [Nat.cast_succ, v.add, ih, step, pow_succ]
  have i : major g = (h.d ^ s 600)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [major, ← u, ← v.add, neg_add_cancel, v.zero]
  rw [← i]
  exact a.coarse

variable (c : Ground h dw)
include c

theorem at_power (n : ℕ) : ExactPrice (dw * n) (h.d ^ n) := by
  rw [mul_comm]
  exact c.exact_d.pow n

theorem tip_price : ExactPrice (dw * s 612) (tip h) := c.at_power _

theorem tip_pos : 0 < tip h := pow_pos c.dial.1 _

theorem toll_price : ExactPrice (-(dw * s 603)) (toll h) :=
  (c.at_power _).inv

theorem toll_pos : 0 < toll h := inv_pos.mpr (pow_pos c.dial.1 _)

theorem toll_low {x : K} (b : 1 / toll h ≤ x) : Low (dw * s 603) x := by
  unfold toll at b
  rw [one_div, inv_inv] at b
  exact (c.at_power _).low.of_abs_le <| by
    rw [abs_of_pos (pow_pos c.dial.1 _)]
    exact b.trans (le_abs_self _)

theorem paid_low {x : K} (b : Between (toll h) x) : Low (inkCost dw) x :=
  (c.toll_low b.1).mono (by price [c.weight])

theorem paid_pos {x : K} (b : Between (toll h) x) : 0 < x :=
  (one_div_pos.mpr c.toll_pos).trans_le b.1

theorem paid {x : K} (b : Between (toll h) x) : Price (-inkCost dw) x :=
  (c.toll_price.price.of_le (c.paid_pos b).le b.2).mono (by price [c.weight])

theorem into {p : K} (hp : |h.ann.x p| ≤ 200 * tip h) :
    |p - h.ann.p₀| < h.ann.wide / 4 := by
  unfold Ann.x tip at hp
  ksolve (dial := c.dial) [hp, c.coarse.a.1, c.coarse.wide.1, c.regular.pdag,
    c.regular.quiet_small, c.regular.near_small]

theorem wide {p : K} (hp : |h.ann.x p| ≤ 200 * tip h) : h.ann.Wide p :=
  (c.into hp).trans <| by ksolve [c.regular.wide.pos]

theorem launch_wide {l} (hl : Base h l) : h.ann.Wide (-l 2) :=
  c.wide (hl.trans (by ksolve [c.tip_pos]))

theorem pitch_high [GenericTheory] {p : ℝ} {x y : K4} (hxy : High p (x - y)) :
    High (p - dw * s 602) (h.ann.pitch x - h.ann.pitch y) := by
  have a := c.regular.pitch_lip x y (size (x - y)) fun i => BigZ.abs_apply_le_size (x - y) i
  have b : Low (dw * s 602) h.ann.len := by
    zprice [c.regular.len.inv, c.regular.len.pos]
  have u : High p (100 * size (x - y)) := by zprice [Cart.high_size.mpr hxy]
  exact (u.div b).of_abs_le (a.trans (le_abs_self _))

theorem height_high [GenericTheory] {p : ℝ} {x y : K4} (hxy : High p (x - y)) :
    High (p - dw * s 602) (h.level x - h.level y) := by
  have a : Price 0 h.ann.a := Price.one.of_le c.regular.a.pos.le c.regular.a_le
  rw [Hall.level, Hall.level, Ann.level, Ann.level, Ann.x, Ann.x,
    ← mul_sub, sub_sub_sub_cancel_right]
  zprice [a, c.pitch_high hxy]

theorem level_high {p : ℝ} {l k : Launch K} (g : High p (l - k)) :
    High p (level h.ann l - level h.ann k) := by
  have a : Price 0 h.ann.a := Price.one.of_le c.regular.a.pos.le c.regular.a_le
  rw [level, level, Ann.x, Ann.x, ← mul_sub, sub_sub_sub_cancel_right, neg_sub_neg]
  have v : High p (k 2 - l 2) := g.sub_symm.apply 2
  zprice [a, v]

theorem ct {r : K} (hr : h.ann.Wide r) : Between (toll h) (h.ann.ct r) := by
  rw [Spine.ct, c.orient, toll]
  have a := c.coarse.ut
  unfold Between at *
  ksolve (dial := c.dial) [c.regular.ℓ_pos hr, a]

theorem cz (r : K) :
    h.ann.cz r = slope h.ann (h.ann.x r) * h.ann.ct r := by
  rw [Spine.cz, Spine.E, Spine.ct, c.orient, slope, h.ann.atDepth_x c.regular.a.pos.ne']
  rw [neg_neg, one_mul, mul_left_comm (_ / h.ann.ut), div_mul_cancel₀ _ c.regular.ut.pos.ne']

end Ground

end

/-!
## A cheap auxiliary nomination

For estimates on the sharper quiet paths, it helps to be able
to apply the flights directly with the stationary metric.
Here we manufacture a nomination which agrees with it and is
very cheap.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)

variable [Request] [Design] [Block] [Zoom] {h : Hall K} {dw : ℝ}

variable (h)

/-- Window factors for clipping the stationary metric. -/
def left (x : K4) : K :=
  2 + (h.ann.pitch x - h.ann.p₀) * (4 * h.ann.wide⁻¹)

def right (x : K4) : K := 4 - left h x

def blank : Background K := fun x =>
  ((left h x).smoothTransition * (right h x).smoothTransition) • h.ann.gCart x

namespace Ground
variable {h} (c : Ground h dw)
include c

theorem blank_eq {x} (hx : |h.level x| ≤ 200 * tip h) :
    blank h x = h.ann.gCart x := by
  have a : 1 ≤ left h x ∧ 1 ≤ right h x := by
    unfold right left
    ksolve [c.into hx]
  rw [blank, K.smoothTransition.one_of_one_le a.1,
    K.smoothTransition.one_of_one_le a.2, one_mul, one_smul]

theorem blank_zero {x} (hx : h.ann.wide / 2 ≤ |h.ann.pitch x - h.ann.p₀|) :
    blank h x = 0 := by
  have a : left h x ≤ 0 ∨ right h x ≤ 0 := by
    unfold right left
    ksolve [hx, c.regular.wide.pos]
  rcases a with a | a <;> simp [blank, K.smoothTransition.zero_of_nonpos a]

theorem lifts_blank : Lifts (blank h) := by
  have v := c.regular.pitch_lifts.sub (.const h.ann.p₀)
  have l : Lifts (left h) := .add (.const _) (v.mul (.const _))
  have r : Lifts (right h) := .sub (.const _) l
  apply LiftsOn.glue₂ (.lt v.abs (.const h.ann.wide))
    (.lt (.const (h.ann.wide / 2)) v.abs)
  · intro x _
    ksolve [c.regular.wide.pos]
  · exact ((l.smoothTransition.mul r.smoothTransition).mono (subset_univ _)).smul
      (c.regular.cart_reg.lifts.mono fun _ hx => hx.2)
  · exact (LiftsOn.const 0).congr fun _ hx => (c.blank_zero hx.2.le).symm

variable [GenericTheory]

theorem hol_blank [ElemTheory] (x : K4) :
    Hol (blank h) (disc (fareCost dw) x) := by
  have f : dw * s 602 ≤ fareCost dw := by price [c.weight]
  have p {y} (hy : y ∈ disc (fareCost dw) x) : High 0 (h.ann.pitch y - h.ann.pitch x) :=
    (c.pitch_high hy).mono (by price [f])
  by_cases hx : x ∈ h.ann.toSpine.tube
  · have ds := disc_anti (x := x) f
    have l : Hol (left h) (disc (fareCost dw) x) :=
      .add (.const _) ((((c.regular.pitch_reg.hol _ hx).mono ds).sub (.const _)).mul (.const _))
    have dl : MapsTo (left h) (disc (fareCost dw) x) (disc 0 (left h x)) := by
      intro y hy
      change High 0 (_ - _)
      rw [left, left, add_sub_add_left_eq_sub, ←sub_mul, sub_sub_sub_cancel_right]
      zprice [p hy, c.regular.wide.inv]
    have r : Hol (right h) (disc (fareCost dw) x) := .sub (.const _) l
    have dr : MapsTo (right h) (disc (fareCost dw) x) (disc 0 (right h x)) := by
      intro y hy
      change High 0 (_ - _)
      rw [right, right, sub_sub_sub_cancel_left]
      exact High.sub_symm (dl hy)
    exact (((hol_smoothTransition _).comp l dl).mul ((hol_smoothTransition _).comp r dr)).smul
      ((c.regular.cart_reg.hol _ hx).mono ds)
  · apply (Hol.const 0).congr
    intro y hy
    symm; apply c.blank_zero
    change ¬ |h.ann.pitch x - h.ann.p₀| < h.ann.wide at hx
    have a : Low 0 (h.ann.wide / 2) := by zprice [c.regular.wide.inv, c.regular.wide.pos]
    ksolve [hx, (p hy).abs_lt a, c.regular.wide.pos]

theorem air_blank [ElemTheory] : Air h (fareCost dw) (blank h) where
  width := ⟨c.lifts_blank, c.hol_blank⟩
  symm x := by
    by_cases hx : h.ann.wide / 2 ≤ |h.ann.pitch x - h.ann.p₀|
    · rw [c.blank_zero hx]; exact Matrix.isSymm_zero
    · have g : x ∈ h.ann.toSpine.tube := lt_of_lt_of_le (not_le.mp hx)
        (by ksolve [c.regular.wide.pos])
      exact (c.regular.cart_symm g).smul _
  drift n _ {x} hx v _ := by
    have e : (blank h - h.ann.gCart) =ᶠ[nhdsZ x] (fun _ => 0) := by
      filter_upwards [disc_mem_nhdsZ (fareCost dw)] with y hy
      rw [Pi.sub_apply, c.blank_eq, sub_self]
      have a : High (dw * s 612) (h.level y - h.level x) :=
        (c.height_high hy).mono (by price [c.weight])
      ksolve [a.abs_lt c.tip_price.low, c.tip_pos, hx]
    rw [iterZ_congr e, iterZ_const_zero, Cart.size_zero]
    exact (pow_pos c.dial.1 _).le

omit [GenericTheory] in
theorem still_blank {l} (hl : Base h l) : Still h (blank h) l :=
  ⟨_, hl.trans_lt (show 5 * tip h < 200 * tip h by ksolve [c.tip_pos]), fun _ => c.blank_eq⟩

end Ground

end

/-!
## Scenes in a flight

A scene fixes the stationary part, one model with its table,
and a reversal partner. In the stationary tube we can replace
the unit trajectories by inexpensive ones.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

/-- A snapshot-independent station, here including leg choice and
working table. -/
structure Scene where
  h : Hall K
  dw : ℝ
  base : Ground h dw
  m : Model
  p : Table K
  e : Bool
  op : Operates h dw m p

namespace Scene

variable (c : Scene)

abbrev ink := inkCost c.dw
abbrev fee := fareCost c.dw
abbrev cost := overhead c.dw

abbrev rise := level c.h.ann

abbrev guide (g : Background K) (F : K → K) :=
  c.p.guide c.h.ann g c.e F

abbrev unit (g : Background K) :=
  c.p.unit c.h c.e g

abbrev ref := c.unit (blank c.h)

structure In (a : Coord K) : Prop where
  height : |c.rise a.1| < 5 * tip c.h
  time : |a.2| < 10

structure Wet (g : Background K) (w : ℝ) : Prop where
  air : Air c.h w g
  fee : c.fee ≤ w

theorem weight : 0 ≤ c.dw := c.base.weight
theorem ink_nn : 0 ≤ c.ink := by price [c.weight]
theorem fee_nn : 0 ≤ c.fee := by price [c.weight]
theorem cost_nn : 0 ≤ c.cost := by price [c.weight]

theorem fare_le : fare c.dw ≤ c.fee := by unfold fare; price [c.weight]

variable {c} {a : Coord K} {g : Background K} {w : ℝ}

theorem rise_lt {R : K} (h : |c.rise a.1| < R) :
    ∀ᶠ b : Coord K in nhdsZ a, |c.rise b.1| < R := by
  obtain ⟨p, k⟩ := exists_low (sub_pos.mpr h).ne'
  filter_upwards [disc_mem_nhdsZ p] with b hb
  have i : High p (c.rise b.1 - c.rise a.1) := c.base.level_high (mem_disc.mp hb).fst
  ksolve [h, i.abs_lt k]

theorem In.germ (h : c.In a) : ∀ᶠ b in nhdsZ a, c.In b := by
  obtain ⟨p, k⟩ := exists_low (sub_pos.mpr h.time).ne'
  filter_upwards [disc_mem_nhdsZ p, rise_lt h.height] with b hb h'
  refine ⟨h', ?_⟩
  have i : High p (b.2 - a.2) := (mem_disc.mp hb).snd
  ksolve [h.time, i.abs_lt k]

theorem In.base (h : c.In a) : Base c.h a.1 := h.height.le

theorem Wet.shoot (h : c.Wet g w) (ha : c.In a) :
    Shoots c.h c.p c.e g 1 w a :=
  c.op.shoot c.e ⟨h.fee, ha.base, ha.time.le, h.air,
    FairZ.one.mono (by price [h.fee, c.fee_nn]),
    show (1 : K) ∈ _ from ⟨by ksolve [], by ksolve []⟩⟩

theorem Wet.cruise (h : c.Wet g w) (ha : c.In a) :
    Cruise c.h c.m c.p c.e g a :=
  c.op.cruise _ h.air (c.fare_le.trans h.fee) ha.base (by ksolve [ha.time])

theorem Wet.still (h : c.Wet g w) (ha : c.In a) (s : Still c.h g a.1) :
    (c.unit g).ride a = c.p.ref c.h c.m c.e a :=
  sub_eq_zero.mp ((h.cruise ha).still s)

def track (c : Scene) := c.p.track c.h.ann c.e (c.m.leg c.e).hinge

theorem In.band (h : c.In a) :
    c.track a ∈ c.h.ann.toSpine.band :=
  c.base.launch_wide h.base

theorem Wet.height (h : c.Wet g w) (ha : c.In a) (s : Still c.h g a.1) :
    c.h.level ((c.unit g).Z a) = c.rise a.1 := by
  rw [Guide.Z, h.still ha s]
  change c.h.ann.x (c.h.ann.pitch (c.h.ann.chart (c.track a))) = _
  rw [c.base.regular.pitch_chart ha.band]
  rfl

theorem In.track_price (ha : c.In a) :
    Price 0 (Fin.tail (c.h.ann.chart (c.track a))) := by
  have k := c.base.regular.locus (c.base.regular.toCharted.into ha.band)
  have p := c.base.regular.longitude ha.band
  have q : Price 0 (AxK.cylrad (c.h.ann.chart (c.track a))) :=
    (show Price 0 (10 : K) by zprice []).of_abs_le (by ksolve [k.1])
  rw [price_pi_iff]
  intro i
  fin_cases i
  · change Price 0 (c.h.ann.chart (c.track a) 1); rw [p.1]; zprice [q]
  · change Price 0 (c.h.ann.chart (c.track a) 2); rw [p.2]; zprice [q]
  · change Price 0 (c.h.ann.chart (c.track a) 3)
    exact Price.one.of_abs_le (by ksolve [k.2])

variable [GenericTheory]

theorem Wet.space (h : c.Wet g w) (ha : c.In a) :
    Price 0 (Fin.tail ((c.unit g).Z a)) := by
  have t : Price 0 (c.p.displacement c.h c.m c.e g a) := Cart.price_size.mp <|
    Price.one.of_le (Cart.size_nonneg _) ((h.cruise ha).small.trans
      (by ksolve (dial := c.base.dial) []))
  rw [price_pi_iff]
  intro i
  have u : Price 0 (Fin.tail ((c.unit g).Z a) i - Fin.tail (c.h.ann.chart (c.track a)) i) :=
    t.fst.apply i.succ
  simpa only [sub_add_cancel] using u.add (ha.track_price.apply i)

variable [ElemTheory]

theorem wet_ref (c : Scene) : c.Wet (blank c.h) c.fee := ⟨c.base.air_blank, le_rfl⟩

theorem Wet.steady (h : c.Wet g w) (ha : c.In a) (s : Still c.h g a.1) :
    (c.unit g).ride a = c.ref.ride a :=
  (h.still ha s).trans <| (c.wet_ref.still ha (c.base.still_blank ha.base)).symm

end Scene

end

/-!
## Cheap launch widths and quiet trajectories

For the blank nomination, we get excellent width for the
unit trajectories, frame, etc.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Zoom]

section

variable {A : Type} [Prices A] [Arcs A]

theorem basis_fair [Sub A] {u : Fin 3 → A → K4} {v : A → K4} {p : ℝ} {x : A}
    (hu : ∀ i, FairZ p x (u i)) (hv : FairZ p x v) :
    FairZ p x (fun y => basis4 (fun i => u i y) (v y)) := by
  refine FairZ.matrix hv.nonneg fun i j => ?_
  induction j using Fin.lastCases with
  | last => simpa only [basis4, Matrix.of_apply, pack, Fin.snoc_last] using hv.apply i
  | cast j => simpa only [basis4, Matrix.of_apply, pack, Fin.snoc_castSucc] using (hu j).apply i

theorem fair_column [AddCommGroup A] [Module K A] [Cart A] [ArcTheory]
    {f : A → K4} {b : K4} {p : ℝ} {x v : A}
    (h : FairZ p x (fun y => f y - b)) (g : Price 0 v) :
    FairZ (2 * p) x (fun y => difZ f y v) := by
  refine (h.dif g).congr fun y hy => ?_
  have k := (h.center (disc_anti (by price [h.nonneg]) hy)).holAt
  have m := k.difZ_add (HolAt.const b) v
  simpa only [sub_add_cancel, difZ_const, add_zero] using m.symm

theorem singleton (i : Fin 3) : Price 0 (Pi.single i 1 : Launch K) := by
  rw [price_pi_iff]
  intro j
  rw [Pi.single_apply]; split <;> zprice []

end

variable [Request] [Design] [Block]
namespace Scene
variable {c : Scene} {a : Coord K}
variable [GenericTheory] [ElemTheory]

theorem probe (ha : c.In a) :
    FairZ c.fee a.1 (c.ref.probe (c.ref.q a.1)) :=
  (c.wet_ref.shoot ha).ready.wide

variable [Geod.Theory]

theorem ride (ha : c.In a) :
    FairZ (10 ^ 10 * c.fee) a (fun b => c.ref.ride b - (c.ref.Z a, 0)) :=
  (c.wet_ref.shoot ha).ready.ride_fair.fst

theorem pos (ha : c.In a) :
    FairZ (10 ^ 10 * c.fee) a (fun b => c.ref.Z b - c.ref.Z a) :=
  (ride ha).fst

theorem momentum (ha : c.In a) :
    FairZ (10 ^ 10 * c.fee) a (fun b => (c.ref.ride b).2) :=
  (ride ha).snd.congr fun _ _ => sub_zero _

variable [ArcTheory]

omit [Geod.Theory] in
theorem frame (ha : c.In a) :
    FairZ c.cost a.1 (fun l => (c.ref.frame l).det) := by
  have q : FairZ c.fee a.1 (fun l => c.ref.q l - c.ref.q a.1) := (probe ha).fst
  have lead : FairZ c.fee a.1 c.ref.lead := (probe ha).snd.fst
  have f : FairZ (2 * c.fee) a.1 c.ref.frame :=
    basis_fair (fun i => fair_column q (singleton i)) (lead.mono (by price [c.fee_nn]))
  exact f.det.mono (by rw [Fintype.card_fin]; price [c.weight])

end Scene

end

/-!
## Rolling in a scene

Retiming and stationary reference formulas. We turn
'quiet out to a little beyond the launch level' into
exact stationarity of rides, even along prefixes.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

namespace Scene
variable (c : Scene)

abbrev strength (r : Roll) := r.strength c.h
abbrev up (r : Roll) := scaleTime c.h r.F r.a
abbrev d (r : Roll) := c.guide r.g r.F

/-- Launch permitting all shootings and in particular the retimed unit one. -/
structure SetUp (r : Roll) : Prop where
  board : Board c.h c.dw r.g r.F r.w r.a
  here : c.In r.a
  there : c.In (c.up r)
  band : c.strength r ∈ Icc 0.95 1.05

/-- Also, there's good room, and we're still in quiet. -/
structure Calm (r : Roll) : Prop extends c.SetUp r where
  room : 10 * c.cost ≤ r.w
  height : 0 < c.rise r.a.1
  low : Low (r.w / 2) (c.rise r.a.1)
  quiet {x} : |c.h.level x| ≤ 1.1 * c.rise r.a.1 → r.g x = c.h.ann.gCart x

def subroll (r : Roll) (j : K) : Roll :=
  { r with a := (r.a.1, r.a.2 * j) }

abbrev back (r : Roll) := ((c.unit r.g).jac (c.up r))⁻¹

variable {c} {r : Roll} {j : K}

theorem SetUp.wet (h : c.SetUp r) : c.Wet r.g r.w :=
  ⟨h.board.air, h.board.fare⟩

theorem SetUp.shoots (h : c.SetUp r) :
    Shoots c.h c.p c.e r.g r.F r.w r.a :=
  c.op.shoot _ h.board

theorem SetUp.subroll (h : c.SetUp r) (hj : j ∈ Icc (0 : K) 1) : c.SetUp (subroll r j) := by
  have a : |r.a.2 * j| < 10 := by ksolve [hj.1, hj.2, h.here.time]
  refine ⟨⟨h.board.fare, h.board.base, a.le, h.board.air, h.board.smooth, h.board.norm⟩,
    ⟨h.here.height, a⟩, ⟨h.there.height, ?_⟩, h.band⟩
  change |c.strength r * (r.a.2 * j)| < _
  rw [← mul_assoc]
  change |(c.up r).2 * j| < _
  ksolve [hj.1, hj.2, h.there.time]

theorem Calm.subroll (h : c.Calm r) (hj : j ∈ Icc (0 : K) 1) : c.Calm (subroll r j) :=
  ⟨h.toSetUp.subroll hj, h.room, h.height, h.low, h.quiet⟩

theorem SetUp.exact (h : c.SetUp r) : ExactPrice 0 (c.strength r) := by
  have l : Low 0 (0.95 : K) := by zprice []
  have u : Price 0 (1.05 : K) := by zprice []
  exact ⟨u.of_le (by ksolve [h.band.1]) h.band.2,
    l.of_abs_le (by ksolve [h.band.1])⟩

theorem SetUp.jac_low (h : c.SetUp r) : Low c.ink ((c.d r).jac r.a).det :=
  low_abs_iff.mp (c.base.paid_low h.shoots.jac)

theorem SetUp.heading [Geod.Theory] [ArcTheory] (h : c.SetUp r) :
    (c.d r).heading r.a = c.strength r • (c.unit r.g).heading (c.up r) :=
  retimed_heading h.shoots.ready (h.wet.shoot h.there).ready rfl h.shoots.pos h.shoots.momentum

theorem Calm.still (h : c.Calm r) : Still c.h r.g r.a.1 :=
  ⟨_, show |c.rise _| < _ from by ksolve [h.height], fun _ => h.quiet⟩

theorem Calm.level (h : c.Calm r) :
    c.h.level ((c.d r).Z r.a) = c.rise r.a.1 :=
  (congrArg _ h.shoots.pos).trans (h.wet.height h.there h.still)

variable [GenericTheory]

theorem Calm.metric (h : c.Calm r) {e} (he : High r.w e) :
    (c.d r).g ((c.d r).Z r.a + e) =
      c.h.ann.gCart ((c.d r).Z r.a + e) := by
  have u := c.base.height_high (x := (c.d r).Z r.a + e) (y := (c.d r).Z r.a)
    (by simpa using he)
  rw [h.level] at u
  have v : Low (r.w - c.dw * s 602) (0.1 * c.rise r.a.1) := by
    zprice [h.low, h.room, c.weight]
  apply h.quiet
  ksolve [u.abs_lt v, h.height]

omit [GenericTheory] in
theorem Calm.tube (h : c.Calm r) : (c.d r).Z r.a ∈ c.h.ann.toSpine.tube := by
  apply c.base.wide
  change |c.h.level _| ≤ _
  rw [h.level]; ksolve [h.here.height, c.base.tip_pos]

theorem SetUp.space (h : c.SetUp r) :
    Price 0 (Fin.tail ((c.d r).Z r.a)) := by
  have e : (c.d r).Z r.a = (c.unit r.g).Z (c.up r) := h.shoots.pos
  rw [e]
  exact h.wet.space h.there

variable [ElemTheory]

theorem Calm.steady (h : c.Calm r) :
    (c.unit r.g).ride (c.up r) = c.ref.ride (c.up r) :=
  h.wet.steady h.there h.still

theorem Calm.pos (h : c.Calm r) :
    (c.d r).Z r.a = c.ref.Z (c.up r) :=
  h.shoots.pos.trans (congrArg Prod.fst h.steady)

theorem Calm.momentum (h : c.Calm r) :
    ((c.d r).ride r.a).2 = c.strength r • (c.ref.ride (c.up r)).2 := by
  rw [← h.steady]; exact h.shoots.momentum

end Scene

end

/-!
## Close readings along a quiet shot

Stability for basic shot data using inexpensive stationary
trajectories.
-/

section

variable [Zoom] {δ : ℝ}
open Filter

theorem sharp_mul {a b x y : K}
    (ha : Price 0 a) (hy : Price 0 y)
    (hx : High δ (a - b)) (h : High δ (x - y)) :
    High δ (a * x - b * y) := by
  rw [← sub_add_sub_cancel (a * x) (a * y), ← mul_sub, ← sub_mul]
  exact ((ha.mul_high h).mono (by price [])).add ((hx.mul_price hy).mono (by price []))

variable [Request] [Design] [Block]
namespace Scene

structure Parallel (c : Scene) (δ : ℝ) (r s' : Roll) : Prop where
  left : c.Calm r
  right : c.Calm s'
  label : High δ (r.a - s'.a)
  speed : High δ (c.strength r - c.strength s')
  margin : 10 * c.cost ≤ δ

variable {c : Scene} {r s' : Roll} {j : K}

theorem timeCheap {a} (ha : c.In a) : Price 0 a.2 :=
  (Price.ofNat 10).of_abs_le (ha.time.le.trans (le_abs_self _))

namespace Parallel
variable (h : c.Parallel δ r s')
include h

theorem subroll (hj : j ∈ Icc (0 : K) 1) :
    c.Parallel δ (Scene.subroll r j) (Scene.subroll s' j) := by
  refine ⟨h.left.subroll hj, h.right.subroll hj, h.label.fst.pair ?_, h.speed, h.margin⟩
  change High δ (r.a.2 * j - s'.a.2 * j)
  rw [← sub_mul]
  simpa only [add_zero, Prod.snd_sub] using h.label.snd.mul_price (Price.one.of_le hj.1 hj.2)

theorem up : High δ (c.up r - c.up s') :=
  h.label.fst.pair (sharp_mul h.left.exact.price (timeCheap h.right.here) h.speed h.label.snd)

theorem mem : c.up r ∈ disc c.cost (c.up s') :=
  h.up.mono (by price [h.margin, c.cost_nn])

theorem frame [GenericTheory] [ElemTheory] [ArcTheory] :
    High (δ - 2 * c.cost) (((c.d r).frame r.a.1).det - ((c.d s').frame s'.a.1).det) :=
  (Scene.frame h.right.here).high_sub
    (h.label.fst.mono (by price [c.cost_nn, h.margin])) h.label.fst

variable [Geod.Theory] [GenericTheory] [ElemTheory] [ArcTheory]

theorem pos :
    High (δ - 2 * c.cost) ((c.d r).Z r.a - (c.d s').Z s'.a) := by
  rw [h.left.pos, h.right.pos]
  have g := ((Scene.pos h.right.there).mono
    (show _ ≤ c.cost by price [c.weight])).high_sub h.mem h.up
  simpa only [sub_self, sub_zero] using g

end Parallel
end Scene

end

/-!
## Driving through a quiet shot

If labels and speed modulations move analytically with
adequate sharpness (warranted by the narrow guard on the
depth movement), we satisfy even the through conditions
on the rays, to the margin of the nomination's quietness.
-/

section

variable [Zoom]

theorem steady_rel {p q : ℝ} {x y : K} (k : High q (x - y)) (l : Low p y) (r : p ≤ q) :
    High 0 ((x - y) / y) := (k.div l).mono (sub_nonneg.mpr r)

variable [Request] [Design] [Block]

namespace Scene
variable (c : Scene)

theorem launch_j (r : Roll) (l : Launch K) :
    (c.d r).j l = r.F (c.rise l) • c.ref.j l := by
  change (_ * _) • _ = _ • ((1 * _) • _)
  rw [one_mul, smul_smul]

/-- Quiet arc, with sharp stability of labels and speeds. -/
structure Drive (δ w : ℝ) (r : K → Roll) : Prop where
  width (t) : (r t).w = w
  pair {t} : t ∈ delta → c.Parallel δ (r t) (r 0)
  arc : Arc (fun t => (r t).a)
  speed (e) : High w e → Arc (fun t => (r t).F (c.rise ((r t).a.1 + e)))

namespace Drive
variable {c} {δ w : ℝ} {r : K → Roll} (h : c.Drive δ w r)
include h

theorem zero : c.Parallel δ (r 0) (r 0) := h.pair High.zero

theorem room : 10 * c.cost ≤ w := (h.width 0) ▸ h.zero.left.room

theorem strength : Arc (fun t => c.strength (r t)) := by
  have a := h.speed _ High.zero
  simp only [add_zero] at a
  exact a

theorem up : Arc (fun t => c.up (r t)) :=
  h.arc.fst.pair (h.strength.mul h.arc.snd)

theorem map : MapsTo (fun t => c.up (r t)) delta (disc c.cost (c.up (r 0))) :=
  fun _ ht => (h.pair ht).mem

theorem prefix_drive {j} (hj : j ∈ Icc (0 : K) 1) :
    c.Drive δ w (fun t => subroll (r t) j) :=
  ⟨h.width, fun ht => (h.pair ht).subroll hj,
    h.arc.fst.pair (h.arc.snd.mul (.const _)), h.speed⟩

theorem steady_speed {t} (ht : t ∈ delta) :
    High 0 (c.strength (r t) - c.strength (r 0)) :=
  (h.pair ht).speed.mono (by price [h.zero.margin, c.cost_nn])

theorem steady_b :
    Geod.Steady (fun t => ((c.d (r t)).target (r t).a).b) := by
  have k {t} (ht : t ∈ delta) : ((c.d (r t)).target (r t).a).b = c.strength (r t) :=
    ((h.pair ht).left.shoots.socket (h.pair ht).left.still).1
  intro t ht
  dsimp only
  rw [k ht, k High.zero]
  exact steady_rel (h.steady_speed ht) h.zero.left.exact.low le_rfl

theorem steady_delta :
    Geod.Steady (fun t => ((c.d (r t)).target (r t).a).delta) := by
  have k {t} (ht : t ∈ delta) : ((c.d (r t)).target (r t).a).delta = c.strength (r t) ^ 2 :=
    ((h.pair ht).left.shoots.socket (h.pair ht).left.still).2
  intro t ht
  dsimp only
  rw [k ht, k High.zero]
  rw [sq, sq]
  exact steady_rel (sharp_mul (h.pair ht).left.exact.price h.zero.left.exact.price
    (h.steady_speed ht) (h.steady_speed ht))
    (h.zero.left.exact.low.mul h.zero.left.exact.low) (by price [])

variable [GenericTheory] [ElemTheory]

theorem probe {e} (he : High w e) :
    Arc (fun t => (c.ref.q ((r t).a.1 + e), c.ref.lead ((r t).a.1 + e),
      c.ref.j ((r t).a.1 + e))) := by
  have k : MapsTo (fun t => (r t).a.1 + e) delta (disc c.fee (r 0).a.1) := by
    intro t ht
    change High _ (_ - _)
    rw [add_sub_right_comm]
    exact ((h.pair ht).label.fst.mono (by price [h.zero.margin, c.weight])).add
      (he.mono (by price [h.room, c.weight]))
  have p := (Scene.probe h.zero.left.here).hol.arc (h.arc.fst.add (.const e)) k
  have q : Arc (fun t => c.ref.q ((r t).a.1 + e) - c.ref.q (r 0).a.1) := p.fst
  have g := q.add (.const (c.ref.q (r 0).a.1))
  simp only [sub_add_cancel] at g
  exact g.pair p.snd

theorem q : Arc (fun t => (c.d (r t)).q (r t).a.1) := by
  have k := (h.probe High.zero).fst
  simp only [add_zero] at k
  exact k

theorem launch {e} (he : High w e) :
    Arc (fun t => (c.d (r t)).probe ((c.d (r t)).q (r t).a.1) ((r t).a.1 + e)) := by
  have p := h.probe he
  have a := ((h.speed _ he).smul p.snd.snd).congr
    (fun t _ => (c.launch_j (r t) ((r t).a.1 + e)).symm)
  exact (p.fst.sub h.q).pair (p.snd.fst.pair a)

variable [Geod.Theory]

theorem pos : Arc (fun t => (c.d (r t)).Z (r t).a) := by
  have k := (Scene.pos h.zero.left.there).mono
    (show _ ≤ c.cost by price [c.weight])
  have p := (k.hol.arc h.up h.map).add (.const (c.ref.Z (c.up (r 0))))
  simp only [sub_add_cancel] at p
  exact p.congr fun _ ht => (h.pair ht).left.pos.symm

theorem ride : Arc (fun t => (c.d (r t)).ride (r t).a) := by
  have k := (Scene.momentum h.zero.left.there).mono
    (show _ ≤ c.cost by price [c.weight])
  exact h.pos.pair ((h.strength.smul (k.hol.arc h.up h.map)).congr
    fun _ ht => (h.pair ht).left.momentum.symm)

variable [ArcTheory]

omit [Geod.Theory] in
theorem steady_frame :
    Geod.Steady (fun t => ((c.d (r t)).frame (r t).a.1).det) := by
  have k : Low c.ink ((c.d (r 0)).frame (r 0).a.1).det :=
    low_abs_iff.mp (c.base.paid_low h.zero.left.shoots.frame)
  exact fun _ ht => steady_rel (h.pair ht).frame k (by price [h.zero.margin, c.weight])

theorem metric {e} (he : High w e) :
    Arc (fun t => (c.d (r t)).g ((c.d (r t)).Z (r t).a + e)) := by
  have p := c.base.regular.cart_reg.hol _ h.zero.left.tube
  refine (p.arc (h.pos.add (.const e)) ?_).congr ?_
  · intro t ht
    change High _ (_ - _)
    rw [add_sub_right_comm]
    exact ((h.pair ht).pos.mono (by price [h.zero.margin, c.weight])).add
      (he.mono (by price [h.room, c.weight]))
  · intro t ht
    exact ((h.pair ht).left.metric (h.width t ▸ he)).symm

theorem along :
    Guide.Along w (fun _ => scale c.h) (fun t => c.d (r t)) (fun t => (r t).a) where
  ready _ ht := (h.width _) ▸ (h.pair ht).left.shoots.ready
  scales := ⟨.const _, .const _, .const _, .const _⟩
  time := h.arc.snd
  launch _ := h.launch
  center _ hj := (h.prefix_drive hj).ride.sub (h.q.pair (.const _))
  metric _ hj _ := (h.prefix_drive hj).metric
  steady_frame := h.steady_frame
  steady_b := h.steady_b
  steady_delta := h.steady_delta

end Drive
end Scene

end

/-!
## Unit motion
-/

section

variable [Zoom]
open Filter
variable [Request] [Design] [Block] [Geod.Theory] [ArcTheory]

namespace Scene

variable {c : Scene} {r : Roll}

namespace SetUp

omit [Geod.Theory] in
theorem hol_up (h : c.SetUp r) : HolAt (scaleTime c.h r.F) r.a :=
  HolAt.id.fst.pair ((h.board.smooth.holAt.comp HolAt.id.fst).mul HolAt.id.snd)

omit [Geod.Theory] in
theorem pos_germ (h : c.SetUp r) :
    (c.d r).Z =ᶠ[nhdsZ r.a] (fun b => (c.unit r.g).Z (scaleTime c.h r.F b)) := by
  have k : FairZ (r.w / 10) r.a.1 (fun l => r.F (c.rise l)) := h.board.smooth
  filter_upwards [h.here.germ, disc_mem_nhdsZ (2 * (r.w / 10) + 0)] with b hb g
  have u : b.1 ∈ disc (r.w / 10) r.a.1 :=
    High.mono (mem_disc.mp g).fst (by price [k.nonneg])
  have d : High 0 (r.F (c.rise b.1) - c.strength r) :=
    k.mapsTo (by price [k.nonneg]) (mem_disc.mp g).fst
  have n : r.F (c.rise b.1) ∈ Icc 0.9 1.1 := by
    have e := d.abs_lt (show Low 0 (0.05 : K) by zprice [])
    rw [mem_Icc]
    ksolve [h.band.1, h.band.2, e]
  have p : Board c.h c.dw r.g r.F r.w b :=
    ⟨h.board.fare, hb.base, hb.time.le, h.board.air, k.center u, n⟩
  exact (c.op.shoot _ p).pos

theorem grad (h : c.SetUp r) {k p z t : K} (hk : ∀ v,
    k * difZ r.f.tile r.a.1 v = p * ((c.d r).j r.a.1 ⬝ᵥ v) + z * v 0 + t * v 1) :
    k • (r.shaft c.h c.p c.e).grad r.t =
      p • ((c.d r).ride r.a).2 + z • c.back r 0 + t • c.back r 1 := by
  have j : ((c.unit r.g).jac (c.up r)).det ≠ 0 :=
    (low_abs_iff.mp (c.base.paid_low (h.wet.shoot h.there).jac)).ne_zero
  exact gradient (d := c.d r) (u := c.unit r.g) h.shoots.ready
    (h.wet.shoot h.there).ready h.jac_low.ne_zero j
    h.hol_up (fun _ => rfl) h.pos_germ hk

end SetUp
end Scene

end

/-!
## Reporting from the torque diagrams
-/

section

open T.Glide
open ZoomCalc.Cart (size)
variable [Zoom]

theorem symm_gram {g : Mat4 K} (v v' : K4) (h : g.IsSymm) : (gram g v v').IsSymm := by
  have e : Geod.bil g v v' = Geod.bil g v' v := by
    unfold Geod.bil
    nth_rw 1 [← h.eq]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gram, e]

namespace Scene
variable [Request] [Design] [Block] (c : Scene)

abbrev D := c.p.chirp c.m
abbrev shaft (r : Roll) := r.shaft c.h c.p c.e
abbrev ct (r : Roll) := c.h.ann.ct (-r.a.1 2)

def diagram (r : Roll) := Bobbin.diagram c.D (c.shaft r) r.t

/-- Inputs for turning (torque and chirp) on this ruling. -/
structure Rated (r : Roll) : Prop extends c.SetUp r where
  matched : Roll.Matched c.h c.dw c.m c.p c.e r

theorem price_D : Price (-c.ink) c.D := by
  have p : Price (-c.ink) c.p.knob := c.base.paid c.op.clipped.knob
  unfold D Table.chirp; split <;> zprice [p, c.ink_nn]

theorem low_D : Low c.ink c.D.det := by
  have e : c.D.det = c.p.knob := by
    unfold D Table.chirp
    split <;> simp [Matrix.det_fin_two]
  rw [e]; exact c.base.paid_low c.op.clipped.knob

variable {c} {r : Roll}
theorem SetUp.ct_paid (k : c.SetUp r) :
    Between (toll c.h) (c.ct r) :=
  c.base.ct (c.base.launch_wide k.here.base)

namespace Rated
variable (k : c.Rated r)
include k

theorem turns : Roll.Turns c.h c.m c.p c.e r :=
  c.op.turn _ k.matched

theorem twist :
    (c.diagram r).twist = -(c.strength r * c.h.ann.len ^ 2) :=
  k.turns.twist

theorem lo :
    (c.diagram r).lo = !![0, c.ct r; 1, 0] := by
  change (c.shaft r).lo = _
  have v : (c.shaft r).leafV = (c.shaft r).v := by
    have b : (c.shaft r).f.bias = 0 := k.matched.bias
    rw [Shaft.leafV, b, Pi.zero_apply, smul_zero, sub_zero]
  rw [Shaft.lo, v]; rfl

end Rated
end Scene

end

/-!
## Calibrating the connector shot

Here we plug the measurements on the shafts into the lens
interface.
-/

section

open T.Glide Filter
open ZoomCalc.Cart (size)
variable [Request] [Design] [Block] [Zoom]

open Lens (Shot)
namespace Scene
variable (c : Scene)

/-- Chirp charge scale. -/
def Q := c.h.d ^ s 607

/-- Chirp shear scale. -/
def P := c.h.d ^ s 606

abbrev qFee := c.dw * s 607
abbrev pFee := c.dw * s 606

theorem q_pos : 0 < c.Q := pow_pos c.base.dial.1 _
theorem p_pos : 0 < c.P := pow_pos c.base.dial.1 _
theorem q_price : ExactPrice c.qFee c.Q := c.base.at_power _
theorem p_price : ExactPrice c.pFee c.P := c.base.at_power _

theorem q_cheap : Price 0 (Chirp.q c.D c.Q) :=
  (price_q c.price_D c.low_D c.q_price.price).mono (by price [c.weight])

theorem p_cheap : Price 0 (Chirp.p c.D c.Q c.P) :=
  (price_p c.price_D c.low_D c.q_price.price c.p_price.price).mono (by price [c.weight])

/-- Ticket for reading off all the quantities. -/
structure Book (r : Roll) (o : Shot K) : Prop extends c.Rated r, Overlay o (c.d r) r.f where
  pos : o.chart.pos =ᶠ[nhdsZ r.a] (c.d r).Z
  q : o.q r.a.1 = Chirp.q c.D c.Q
  p : o.p r.a.1 = Chirp.p c.D c.Q c.P

theorem j_zero (r : Roll) :
    (c.d r).j r.a.1 0 = c.strength r * c.p.axial (c.rise r.a.1) := mul_one _

variable {c} {r : Roll} {o : Shot K}

theorem SetUp.j_low (k : c.SetUp r) :
    Low c.ink ((c.d r).j r.a.1 0) := by
  rw [c.j_zero]
  have u := c.base.paid_low (c.op.clipped.axial (c.rise r.a.1))
  zprice [u, k.exact]

namespace Book
variable (k : c.Book r o)
include k

theorem token : Token r.w o (c.d r) r.f r.a :=
  ⟨k.toOverlay, k.pos, ⟨_, k.matched.ready.guide⟩, k.matched.ready.fringe⟩

variable [LensTheory]

theorem head : o.head 0 r.a = (c.d r).heading r.a := k.token.facts.head

theorem core : o.core r.a = (c.d r).jac r.a := k.token.facts.core

theorem opt : o.opt 0 r.a 0 = (c.d r).j r.a.1 0 := by rw [k.token.facts.opt]; rfl

theorem ratio : o.ratio r.a = (c.diagram r).b :=
  k.token.facts.ratio k.jac_low.ne_zero

theorem marked : (c.shaft r).Marked r.w o r.t :=
  ⟨k.token, k.matched.ready.basis⟩

theorem screen : o.screen 0 r.a = (c.diagram r).gamma :=
  k.marked.gram.gamma

theorem screen' : difZ (o.screen 0) r.a (0, 1) = (c.diagram r).gamma' :=
  k.marked.gram.rate

theorem sep : o.separation r.a = (c.diagram r).gap / (c.shaft r).tv ^ 2 :=
  diagram_sep k.matched.ready k.marked k.jac_low.ne_zero
    (c.base.paid_pos k.turns.ratio).ne' k.matched.kappa _

theorem setup :
    (c.shaft r).Setup (c.diagram r).H c.Q c.P o r.t := by
  have e : (c.shaft r).lo * (c.diagram r).H = c.D :=
    (c.diagram r).lo_H k.marked.basis.lo
  exact ⟨by rw [e]; exact k.q, by rw [e]; exact k.p, c.q_pos,
    c.base.paid_pos k.turns.det, c.base.paid_pos k.turns.diagonal⟩

theorem charge : o.charge r.a = (c.diagram r).charge c.Q :=
  (k.marked.formulas k.setup).charge

theorem tilt : o.tilt r.a = (c.diagram r).tilt c.P :=
  (k.marked.formulas k.setup).tilt

theorem rate : o.rate r.a = (c.diagram r).rate c.P :=
  (k.marked.formulas k.setup).rate

theorem gain : o.gain r.a = (c.diagram r).gain c.Q c.P :=
  (k.marked.formulas k.setup).gain

end Book
end Scene

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Bobbin
