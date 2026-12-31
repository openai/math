module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor.Motor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Final
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Slope.Slope

/-!
# Contract: making an annulus from orbit data

* `Fueled`: domain, links, rates, metric bounds, through-order-ten
  bounds on orbit data, orbit equations. Not yet using vacuum.
* `Lit`: low tests on pose and orbit data.
* `Thrust`: additional tests after tuning (e.g., convexity).
* For bare annuli, assuming these and vacuum we get our full slate;
  see `Kit`. Even without `Thrust`, we get the regularity needed
  for e.g. the spin calculation; see the `Wing` contract.
* For final annuli, a raw test. Automatic at the block zoom given
  `Lit`, `Thrust` and some further metric bounds. Given this test and
  `Fueled` -- even at other zooms -- we get again our full slate,
  this time able to bootstrap vacuum; see `Echoed`.

Some common conclusions (`Runs`) also help with comparisons between
annuli.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Stage Quay ZoomCalc.Cart

namespace Pattern

variable (P : Pattern)

structure Valid : Prop where
  one_le : 1 ≤ P.M
  tiny : 0 < P.u.W ∧ P.u.W < 1 / 10^10
  net : Anchor.Works P.M P.q P.Main P.net

variable [Request] [Design] [Block]

/-- Width allowed, in orbit data and in Cartesian engine data respectively.
Here at block prices. -/
def rollWidth : Mode → ℝ
| .bare => s 282
| .final => 10^10 * inputWidth P.lane

def width : Mode → ℝ
| .bare => s 404
| .final => P.rollWidth .final

def cost : Mode → ℝ
| .bare => s 410
| .final => annWidth P.lane

/-- Extra room for reading. -/
def more : Pin := { P.u with W := 2 * P.u.W }

end Pattern

variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Board.Theory]
variable (P : Pattern)

namespace Engine

section
variable [Zoom] (e : Engine)

abbrev patch := Wing.patch (e.belt P) e.U
abbrev pp := e.boost.pp (e.belt P) e.g

/-- Basic input. Here `t` is a weight (1 or 0 in usage; 0 at late steps). -/
structure Fueled (t : ℝ) (k : Mode) : Prop where
  mag : e.mag.Valid t
  belt : (e.belt P).Link e.raw.belt
  boost : e.boost.Link e.raw.boost
  link : Quay.Link P.more e.roll e.raw.roll
  retreat (m) : Wing.Retreat (e.belt P) (e.form P k m).toSpine e.U (t * P.width k)
  rate (f) : Rate (t * P.rollWidth k) P.more.strip (e.roll.val f)
  low (f) : Sailor.Through 10 (K.real P.M) P.more.strip (e.roll.val f)
  path {p n} (s) : P.u.Room p n → e.roll.z p n s ∈ e.U
  orbit {p} : P.u.Room p 0 → e.roll.Orbit (K.real P.orient) (e.pp P) p
  normal {p n} : P.u.Room p n → e.roll.Normal (e.pp P) p n
  profile {p} : P.u.Room p 0 → e.roll.Profile (K.real P.orient) (e.pp P) p
  loops {p n} : P.more.Room p n → ∀ d, Turn d → e.roll.Loops p n d
  rev {p n} : P.more.Room p n → e.roll.Reversible p n

def Box (p n : K) : Prop :=
  |p - P.u.ref| ≤ 100 * P.u.wide ∧ |n| ≤ 100 * P.u.wide

def Interior (H x : K) : Prop := 1 < H * x ∧ x < H

/-- Initial tests, through low order. H can be a large ordinary
constant. -/
structure Lit (H : K) (p₀ : K) : Prop where
  center : |p₀ - P.u.ref| < P.u.wide / 200
  ut : Interior H (e.boost.ut * e.mag.h / (e.belt P).len)
  uz : Interior H (e.boost.uz * e.mag.h / (e.belt P).len)
  vz : Interior H (e.boost.vz / e.mag.h / (e.belt P).len)
  slope : |3 * K.real (√3) * e.boost.uz - e.boost.ut| < 0.001 * e.boost.ut
  ell {p} : Box P p 0 → |e.roll.ℓ p - 1| < 0.01
  mean {p} : Box P p 0 → |e.roll.mean p 0 - 1| < 0.01
  vel {p} : Box P p 0 → ∀ s, |s| ≤ 8 → |e.roll.vel p s 0 - 1| < 0.01
  pos {p} : Box P p 0 → ∀ s, |s| ≤ 8 →
    1 < K.real P.M * e.roll.A p s ∧ 1 < K.real P.M * e.roll.ρ p s ∧
      1 < K.real P.M * e.roll.ξ p s
  sample {p} : Box P p 0 → ∀ s ∈ P.net.points,
    |e.roll.A p (K.real s) - K.real (P.q.A s)| < K.real P.net.δ ∧
    |e.roll.B p (K.real s) - K.real (P.q.B s)| < K.real P.net.δ ∧
    |e.roll.ρ p (K.real s) - K.real (P.q.ρ s)| < K.real P.net.δ ∧
    |e.roll.ξ p (K.real s) - K.real (P.q.ξ s)| < K.real P.net.δ
  pose {p n} : Box P p n → ∀ s, |s| ≤ 8 →
    size (e.roll.z p n s - circle s) < 1 / 10^7 ∧
    size (difZ (e.roll.z · n s) p 1 + K.real P.orient • circle s) < 1 / 10^7 ∧
    size (difZ (e.roll.z p · s) n 1 - K.real P.orient • circle s) < 1 / 10^7 ∧
    size (difZ (e.roll.z p n) s 1 - tangent s) < 1 / 10^7
  disk (h : ¬ P.Main) {p} : Box P p 0 → ∀ s, |s| ≤ 8 →
    size (difZ (e.roll.zs p) s 1 + circle s) < 1 / 10^7

def wr (p : K) : K :=
  Slope.wr e.roll.Φ (fun x => e.boost.ut * e.roll.mean x 0) e.roll.Ω p

/-- Pitch zones used in tests. -/
def Near (p₀ p : K) : Prop := |p-p₀| ≤ e.mag.h ^ 4

/-- Tests after tuning. -/
structure Thrust (H : K) (m : Mark K) : Prop where
  right (h : P.Main) : Interior H (m.Rmark / unitOff e.mag)
  left (h : P.Main) : Interior H (m.Lmark / unitOff e.mag)
  bends (h : P.Main) {p s} : e.Near m.p₀ p →
    (|s| ≤ 2 * m.Rmark ∨ |s - K.pi| ≤ 2 * m.Lmark) →
    |e.roll.bend p s - e.mag.pow P.depth| < e.mag.pow P.depth / 10^7
  bow (h : P.Main) {p} : e.Near m.p₀ p →
    ∀ s, 0 ≤ s → s ≤ 0.2 → e.roll.zs p s 0 < e.mag.h
  rank {p} : |p - m.p₀| ≤ e.mag.pow (s 460) → e.mag.pow (s 450) < |e.wr p|

open scoped Matrix.Norms.Elementwise

structure Paper (t : ℝ) (m : Mark K) (g : Hy MetricR) (r : Hy (Mark ℝ)) : Prop where
  metric : e.g = shadowMetric g
  mark : m.Link r
  center : |m.pdag - m.p₀| ≤ e.mag.pow (P.quiet .final) / 8
  rate : RateZ g (e.patch P) (-(t * P.width .final)) (t * P.width .final)

/-- Additional metric bounds for iteration. -/
structure Sturdy (H : K) : Prop where
  cart {x} : x ∈ e.patch P → ∀ n : ℕ, n ≤ 2 →
    ∀ v : Fin n → KV 4, (∀ i, size (v i) ≤ 1) →
      ((e.belt P).len / e.mag.h)^n * size (iterZ n e.g x v) < H
  inv {x} : x ∈ e.patch P → size ((e.g x)⁻¹) < H

def w (t : ℝ) (k : Mode) : ℝ := Board.cost (t * P.width k)

/-- Basic result (e.g., using only `Lit`). -/
structure Runs (t : ℝ) (k : Mode) (m : Mark K) : Prop where
  applied : Board.Applied Board.Theory.protocol P.u (e.belt P) (e.form P k m).toSpine e.roll
    (t * P.width k) (e.raw.maps P)
  ready : Wing.Ready P.u (e.belt P) (e.form P k m).toSpine e.roll e.U (w P t k)
  results : Wing.Results (e.belt P) (e.form P k m).toSpine e.roll (w P t k)
  ut : |e.boost.ut| ≤ 1
  uz : |e.boost.uz| ≤ 1
  vz : |e.boost.vz| ≤ 1
  patch : (e.form P k m).toSpine.tube ⊆ e.patch P

/-- Two engines on block (same zoom). -/
structure Close (e' : Engine) (r : ℝ) : Prop where
  boost : e.boost = e'.boost
  close (f x) : x ∈ P.u.strip → Price r (e.roll.val f x - e'.roll.val f x)

end

variable (e : Engine)

/-- Bare annulus result. -/
structure Ready (m : Mark K) : Prop where
  kit : Kit P.lane (e.form P .bare m)
  pitch : (e.form P .bare m).toSpine.PitchRaw (s 410) (e.pitchR P)
  slope : Slope.Ready (e.form P .bare m).toSpine (s 450)
  rank : Slope.Rank (e.form P .bare m).toSpine m.p₀ (s 450)

/-- Comparisons at block zoom. -/
structure Comparison (b c : Spine K) (r : ℝ) : Prop extends Spine.Compare P.lane b c r where
  freq {p} : b.Wide p → c.Wide p →
    Price r (b.Φ p - c.Φ p) ∧ Price r (b.τ p - c.τ p) ∧ Price r (b.Ω p - c.Ω p)

end Engine

section

variable [Cap] [Zoom] (a : Belt) (b : Ann K) (r : Hy (Ann ℝ)) (w : ℝ)

/-- Vacuum bootstrap hypothesis. -/
def Oracle : Prop :=
  Ann.shadow r = b → b.Regular w → b.Link r →
  b.toSpine.PitchRaw w r.pitch → b.toSpine.tube ⊆ a.areaPad →
  b.toSpine.Vacuum (lambda a.mag)

/-- Final annulus result. -/
structure Clears : Prop extends Echoed a b r w where
  shadow : Ann.shadow r = b
  bow : a.lane = .main → b.toSpine.Bow a.mag.h
  chart : TameZ r.chart b.toSpine.band
  sound : Slope.Sound b.toSpine w

end

structure Program where
  /-- Envelope required in cap. -/
  limit : ℝ → ℝ
  test : ℝ → Stock → MetricR → Mark ℝ → Prop

structure Works (d : Program) : Prop where
  runs {H : ℝ} {e : Engine} {k} {m : Mark K} :
    1 ≤ H → e.mag = .base → e.Fueled P 1 k →
    e.Lit P (K.real H) m.p₀ →
    e.Runs P 1 k m

  ready {H : ℝ} {e : Engine} {m : Mark K} :
    1 ≤ H → e.mag = .base → e.Fueled P 1 .bare →
    e.Lit P (K.real H) m.p₀ → e.Thrust P (K.real H) m → m.pdag = m.p₀ →
    (∀ x ∈ e.patch P, EE.Spot.ricci e.g x = 0) →
    e.Ready P m

  compare {e e' : Engine} {k k' m m' r} :
    e.mag = .base → e'.mag = .base →
    e.Runs P 1 k m → e'.Runs P 1 k' m' →
    0 < r → e.Close P e' r →
    Engine.Comparison P (e.form P k m).toSpine (e'.form P k' m').toSpine r

  passes {H : ℝ} {e : Engine} {m} {g : Hy MetricR} {r : Hy (Mark ℝ)} :
    1 ≤ H → e.mag = .base → e.Fueled P 1 .final → e.Paper P 1 m g r →
    e.Lit P (K.real H) m.p₀ → e.Thrust P (K.real H) m → e.Sturdy P (K.real H) →
    Ev (d.test H e.raw g r)

  solves [Cap] [Zoom] {H t : ℝ} {e : Engine} {m} {g : Hy MetricR} {r : Hy (Mark ℝ)} :
    1 ≤ H → e.Fueled P t .final → e.Paper P t m g r → Ev (d.test H e.raw g r) →
    d.limit H ≤ Cap.C → e.patch P ⊆ (e.belt P).areaPad →
    Oracle (e.belt P) (e.form P .final m) (e.write P g r) (t * P.cost .final) →
    Clears (e.belt P) (e.form P .final m) (e.write P g r) (t * P.cost .final)

class Theory : Prop where
  motor (P : Pattern) : P.Valid → ∃ d, Works P d

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor
