module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.ArrivalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere

/-!
# Shooting to null infinity

API for final slopes and high-order smoothness and stability of rays that
arrive at scri. We label scri generators by their angle at time zero.

See `RayAPI`. This file has the definitions (`Cyl` namespace) and contract
(`RayAPI`). Its proof is in the rest of this folder.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics

set_option autoImplicit false

open scoped Extensions.Matrix

open Set Filter Kerr SmoothBranching.Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

namespace Cyl
open SmoothBranching

variable (c : Cyl)

/-! ### Scri charts and slopes -/

/-- Endpoint chart. Time is cylindrical coordinate time, not Bondi time. -/
def faceChart (β : Bool) (q : ℝ × V 2) : V 4 :=
  c.face 0 q.1 (sph.param β q.2)

/-- Terminal slope, in chart coordinates, from a terminal spacetime covector
normalized to send the chart time-direction to one. -/
def slope (β : Bool) (q : ℝ × V 2) (p : V 4) : V 2 :=
  fun j ↦ -(p ⬝ᵥ fderiv ℝ (c.faceChart β) q (0, Pi.single j 1))

/-- Null and normalized. -/
def Tip (Q p : V 4) : Prop :=
  p ⬝ᵥ c.gen Q = 1 ∧ bil (c.g Q)⁻¹ p p = 0

/-- Properties of an endpoint chart. -/
structure ChartAt (β : Bool) (q : ℝ × V 2) : Prop where
  cd : ContDiffAt ℝ 2 (c.faceChart β) q
  gen : fderiv ℝ (c.faceChart β) q (1, 0) = c.gen (c.faceChart β q)
  inj : Function.Injective (fderiv ℝ (c.faceChart β) q)
  tangent (v) : grad x (c.faceChart β q) ⬝ᵥ v = 0 ↔
    ∃ d, fderiv ℝ (c.faceChart β) q d = v
  pair {p} : c.Tip (c.faceChart β q) p → ∀ d,
    p ⬝ᵥ fderiv ℝ (c.faceChart β) q d = d.1 - c.slope β q p ⬝ᵥ d.2
  slope_inj {p p'} : c.Tip (c.faceChart β q) p → c.Tip (c.faceChart β q) p' →
    c.slope β q p = c.slope β q p' → p = p'
  slope_cd (p) :
    ContDiffAt ℝ 1 (fun a ↦ c.slope β a.1 a.2) (q, p)

/-! ### Forward shooting from slice zero -/

structure Launched (e : Phase) (r : Ray) : Prop extends Ends c r where
  a : r.a = 0
  start : r.f 0 = e

def Hit (e : Phase) : Prop := ∃ r, c.Launched e r

open Classical in
def shoot (e : Phase) : Ray :=
  if h : c.Hit e then h.choose else ⟨0, 0, fun _ ↦ e⟩

lemma shoot_spec {e} (h : c.Hit e) : c.Launched e (c.shoot e) := by
  rw [shoot, dite_eq_left h]
  exact h.choose_spec

def time (e : Phase) : ℝ := (c.shoot e).b

/-- Sky label. Used when `Hit`. -/
def hit (e : Phase) : V 3 :=
  c.label 0 (c.shoot e).dst

/-- Image of the phase-space point in a chart, including terminal covector data.
Used when `Hit` and in the chart. -/
def shot (β : Bool) (e : Phase) : (ℝ × V 2) × ℝ × V 2 :=
  let q := (c.time e, sph.proj β (c.hit e))
  (q, c.weight (c.shoot e), c.slope β q (c.endCov (c.shoot e)))

structure ShootSpec (e : Phase) (r : Ray) : Prop where
  pos : 0 < c.time e
  time : c.time e = r.b
  unit : rad (c.hit e) = 1
  face : c.face 0 (c.time e) (c.hit e) = r.dst
  weight (β) : (c.shot β e).2.1 = c.weight r
  weight_pos (β) : 0 < (c.shot β e).2.1
  slope (β) : (c.shot β e).2.2 = c.slope β (c.shot β e).1 (c.endCov r)
  chart (β) : sph.denom β (c.hit e) ≠ 0 → c.faceChart β (c.shot β e).1 = r.dst

/-- Liouville form preservation at the null endpoint. -/
def ShootContact (e : Phase) : Prop :=
  ∀ β, sph.denom β (c.hit e) ≠ 0 → ∀ v,
    let out := c.shot β e
    let d := (fderiv ℝ (c.shot β) e v).1
    out.2.1 * (d.1 - out.2.2 ⬝ᵥ d.2) = taut e v

structure ShootAt (k : ℕ) (e : Phase) : Prop where
  lives : ∀ᶠ e' in 𝓝 e, c.Hit e'
  time : ContDiffAt ℝ k c.time e
  hit : ContDiffAt ℝ k c.hit e
  shot (β) : sph.denom β (c.hit e) ≠ 0 → ContDiffAt ℝ ↑(k - 1) (c.shot β) e
  contact : c.ShootContact e

structure ShootTends (k : ℕ) {ι : Type} (l : Filter ι) (ci : ι → Cyl) (c : Cyl)
    (e : Phase) : Prop where
  lives : ∀ᶠ p in l ×ˢ 𝓝 e, (ci p.1).Hit p.2
  time : TendsCAt k l (fun i ↦ (ci i).time) c.time e
  hit : TendsCAt k l (fun i ↦ (ci i).hit) c.hit e
  shot (β) : sph.denom β (c.hit e) ≠ 0 →
    TendsCAt ↑(k - 1) l (fun i ↦ (ci i).shot β) (c.shot β) e

/-! ### Local backward traces -/

/-- Endpoint coordinates and slope. -/
abbrev FanBase := (ℝ × V 2) × V 2

/-- A fan explores backwards from the scri chart with given slope,
parametrized by depth `x = y ^ M`. -/
def fan (M : ℕ) (β : Bool) (v : ℝ × FanBase → V 4) (p : ℝ × FanBase) : V 4 :=
  c.faceChart β p.2.1 + (p.1 ^ M) • v p

def FanTip (β : Bool) (v : ℝ × FanBase → V 4) (l : FanBase) : Prop :=
  let P := c.faceChart β l.1
  let w := v (0, l)
  fderiv ℝ x P w = 1 ∧ w 0 < 0 ∧ bil (c.g P) w w = 0 ∧
  ∃ a > 0, ∀ d, bil (c.g P) w (fderiv ℝ (c.faceChart β) l.1 d) = a * (d.1 - l.2 ⬝ᵥ d.2)

def FanLeg (M : ℕ) (β : Bool) (v : ℝ × FanBase → V 4) (p : ℝ × FanBase) : Prop :=
  let Q := c.fan M β v p
  let D := fderiv ℝ (c.fan M β v) p
  x Q = p.1 ^ M ∧
  (∃ r, c.Ends r ∧ r.src = Q ∧ r.dst = c.faceChart β p.2.1 ∧
    c.slope β p.2.1 (c.endCov r) = p.2.2) ∧
  D (1, 0) 0 < 0 ∧
  ∀ d : ℝ × FanBase, d.2.1.1 = p.2.2 ⬝ᵥ d.2.1.2 →
    bil (c.g Q) (D (1, 0)) (D d) = 0

/-- The extended position has a first-order depth expansion with C¹
coefficient in y and labels. -/
structure Fan (M : ℕ) (β : Bool) (v : ℝ × FanBase → V 4) (l : FanBase) : Prop where
  cd_v : ContDiffAt ℝ 1 v (0, l)
  cd : ContDiffAt ℝ 1 (c.fan M β v) (0, l)
  tip : c.FanTip β v l
  leg : ∀ᶠ p in 𝓝 ((0 : ℝ), l), 0 < p.1 → c.FanLeg M β v p

end Cyl

class RayAPI : Prop where
  chart {c : Cyl} {k M} :
    c.Good k M → 0 ∈ c.times → ∀ β q, 0 < q.1 → c.ChartAt β q
  tip {c : Cyl} {k M r} : c.Good k M → c.Ends r → c.Tip r.dst (c.endCov r)
  backward {c : Cyl} {k M r r'} : c.Good k M → c.Ends r → c.Ends r' →
    r.dst = r'.dst → c.endCov r = c.endCov r' →
    ∀ t ∈ Icc r.a r.b, t ∈ Icc r'.a r'.b → r.pos t = r'.pos t
  spec {c : Cyl} {k M e r} : c.Good k M → c.Launched e r → c.ShootSpec e r
  smooth {c : Cyl} {k M e} : c.Good k M → c.Outflow → c.Hit e → c.ShootAt k e
  tends {ι : Type} {c : Cyl} {k M e} {l : Filter ι} {ci : ι → Cyl} :
    Cyl.Tends k M l ci c → c.Outflow → c.Hit e → Cyl.ShootTends k l ci c e
  fan {c : Cyl} {k M} (β : Bool) :
    c.Good k M → 0 ∈ c.times →
    ∃ v, ∀ l : Cyl.FanBase, 0 < l.1.1 → c.Fan M β v l

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics
