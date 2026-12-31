module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.End
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Compact slab geometry for the reference cap

Cf. ADS seed (Cap) and tube. We use a *single* compact slab for

* the cap spacetime from pulse data (including the late fill),
* probing it with wave packets and changing the early part of the seed,
* insertion of the actual exterior through peel, and
* the core for exit through the tip.

In fact we can work with a simple time foliation all the way up to
and across the tip, including extension through both sides of scri.
An early sector is distinguished by *gates*: we can cut there using
surfaces close to characteristic, but still spacelike.

Coordinates used (all approaching physical past with increasing time):

* slab `(t,x)`, `0 ≤ t ≤ 0.25`, radius `R`;
* base or axial `(T,x)` (would be rectangular in flat space, still compact);
* native `(t',rω)` of EF type, `u=t'-r`. Bottom `t=0` has `t'=2-δ`;
* port or end chart `(u,(1+v)ω)`, `v=1/r`, used e.g. for Bondi fields;
* `phase` or `s=T-R+0.5`, a function of `u` (0 at the key peel value `u=0`).

This file sets up coordinates and model metrics and specifies
a contract for their basic geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### Coordinates -/

def R (x : V 4) : ℝ := rad (sp x)

def slab : Set (V 4) :=
  {x | x 0 ∈ Icc 0 0.25 ∧ R x ≤ 0.29}

/-- `phase` value corresponding to retarded time `u`. -/
def label (u : ℝ) : ℝ := 0.5 - 2 / (4 + u)

/-- End rectangle from retarded time -2 up to u. -/
def harbor (u : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Ioo (-2) u ∧ Align.v z ∈ Ioo (-0.01) 0.54}

/-- Two parameters fixing our slab geometry. Both small and positive. -/
structure Deck where
  δ : ℝ
  ε : ℝ

namespace Deck

variable (D : Deck)

structure Good : Prop where
  delta : D.δ ∈ Ioc 0 0.01
  eps : D.ε ∈ Ioc 0 1e-8

def cap : ℝ := 2 - D.δ
def a : ℝ := (4 + D.cap)⁻¹

def bottom (r : ℝ) : ℝ := -D.a - √(r ^ 2 + D.a ^ 2)
def top (r : ℝ) : ℝ := 2 * D.ε - √(r ^ 2 + D.ε ^ 2)
def lapse (r : ℝ) : ℝ := 4 * (D.top r - D.bottom r)

def T (x : V 4) : ℝ := D.bottom (R x) + D.lapse (R x) * x 0

/-- Slab to base chart. -/
def base (x : V 4) : V 4 := tx (D.T x) (sp x)

def unBase (y : V 4) : V 4 :=
  tx ((y 0 - D.bottom (R y)) / D.lapse (R y)) (sp y)

def p (x : V 4) : ℝ := (R x - D.T x) / 2
def q (x : V 4) : ℝ := -(R x + D.T x) / 2

/-- Flat conformal defining function in base gauge (`2pq`). -/
def omg (x : V 4) : ℝ := (D.T x ^ 2 - R x ^ 2) / 2

/-- Slab to native chart (before scri). -/
def native (x : V 4) : V 4 :=
  tx (-D.T x / D.omg x - 4) ((D.omg x)⁻¹ • sp x)

def unNative (y : V 4) : V 4 :=
  let v := y 0 + 4
  let o := 2 / (v ^ 2 - R y ^ 2)
  D.unBase (tx (-v * o) (o • sp y))

/-- Restriction to bottom slices. -/
def floor (x : V 3) : V 3 := sp (D.native (tx 0 x))
def unFloor (y : V 3) : V 3 := sp (D.unNative (tx D.cap y))

def phase (x : V 4) : ℝ := D.T x - R x + 0.5
def ret (x : V 4) : ℝ := (D.p x)⁻¹ - 4
def depth (x : V 4) : ℝ := D.omg x / R x

/-- Slab to end chart. -/
def port (x : V 4) : V 4 :=
  tx (D.ret x) ((1 + D.depth x) • dir (sp x))

def dock (z : V 4) : V 4 :=
  let p := (4 + z 0)⁻¹
  let q := Align.v z / (2 + (4 + z 0) * Align.v z)
  D.unBase (tx (-p - q) ((p - q) • dir (sp z)))

/-- Time of the ring when u=0: `p=.25,q=.1`. -/
def star : ℝ := (-0.35 - D.bottom 0.15) / D.lapse 0.15

/-! ### Sectors -/

/-- Early part of the slab (through retarded time δ/2). -/
def early : Set (V 4) := {x ∈ slab | D.phase x ≤ label (D.δ / 2)}

/-- Gate function: for k small and positive, use for levels near 0.
Spacelike for the model metrics. -/
def gate (k : ℝ) (x : V 4) : ℝ := D.phase x + k * R x

/-- Gate coordinate for the side (negative = well within the side).
Agrees with `1000 * (gate .01 + .02)` on the range [0,6]. -/
def side (x : V 4) : ℝ :=
  let b := 1000 * (D.gate 0.01 x + 0.02)
  b + Real.smoothTransition (b - 7) * (8 - b)
    + Real.smoothTransition (-1 - b) * (-2 - b)

/-! ### Metrics -/

/-- Adjust the conformal factor, to use physical gauge where `omg`
is not small (particularly around bottom and the ring). -/
def factor (x : V 4) : ℝ :=
  1 + Real.smoothTransition (100 * D.omg x - 1) * ((D.omg x)⁻¹ - 1)

def defining (x : V 4) : ℝ := D.factor x * D.omg x

def fromNative (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  D.defining x ^ 2 • Coord.pullback D.native g x

def fromEnd (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (D.factor x * R x) ^ 2 • Coord.pullback D.port g x

def flat : V 4 → Mat 4 4 := fun x =>
  D.factor x ^ 2 • pull (eta 4) (jacmat D.base x)

/-- Vaidya coefficient in base chart (before conformal factor). -/
def coeff (mass : ℝ) (x : V 4) : ℝ :=
  2 * mass * D.depth x * (D.q x / D.p x) ^ 2

def vaidya (mass : ℝ) (x : V 4) : Mat 4 4 :=
  let n := tx 1 (-dir (sp x))
  D.factor x ^ 2 • pull (eta 4 + D.coeff mass x • vecMulVec n n) (jacmat D.base x)

end Deck

/-- In native coordinates, the tail variation used in the filling argument.
Mass and spin aspects to leading order. -/
def tailVar (p x : V 4) : Mat 4 4 :=
  let r := rad (sp x)
  let u := tx 1 (-r⁻¹ • sp x)
  let y := tx 0 (sp p ⨯₃ sp x)
  (p 0 / r) • vecMulVec u u + (r⁻¹ ^ 3) • (vecMulVec u y + vecMulVec y u)

/-- Tail variation in the end chart. -/
def tailEnd (p z : V 4) : Mat 4 4 :=
  let u : V 4 := tx 1 0
  let y := tx 0 ((R z)⁻¹ • (sp p ⨯₃ dir (sp z)))
  Align.v z ^ 3 • (p 0 • vecMulVec u u + vecMulVec u y + vecMulVec y u)

/-- Model with specified mass, in the end chart. -/
def vaidyaEnd (mass : ℝ) (z : V 4) : Mat 4 4 :=
  Align.schwEnd z + tailEnd (tx (2 * mass - 2) 0) z

/-! ### Geometry contract -/

/-- Chart identities through a point. -/
structure ChartAt {n : ℕ} (f g : V n → V n) (x : V n) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  cd_inv : ContDiffAt ℝ ∞ g (f x)
  left : g ∘ f =ᶠ[𝓝 x] id
  right : f ∘ g =ᶠ[𝓝 (f x)] id
  det : (jacmat f x).det ≠ 0

lemma ChartAt.eq {n : ℕ} {f g : V n → V n} {x : V n} (h : ChartAt f g x) :
    g (f x) = x :=
  h.left.eq_of_nhds

namespace Deck

variable (D : Deck)

def slope (x : V 4) : ℝ :=
  let r := R x
  (-(1 - 4 * x 0)) * r / √(r ^ 2 + D.a ^ 2) - 4 * x 0 * r / √(r ^ 2 + D.ε ^ 2)

/-- Differential of gate. -/
def dgate (k : ℝ) (x : V 4) : V 4 := fun i => pd i (D.gate k) x

/-- Signed gap to the native r=3 surface. -/
def mark (x : V 4) : ℝ := R x - 3 * D.omg x

/-- Domain for switching to the port. -/
def domain : Set (V 4) :=
  {x | 0 < R x ∧ 0 < D.p x ∧ -1 < D.depth x}

/-- Conditions for using native coordinates. Used even on
the late side (before scri). -/
def Physical (x : V 4) : Prop :=
  D.T x < 0 ∧ 0 < D.omg x

/-- Read-off on the early sector. -/
structure EarlyFacts (x : V 4) : Prop where
  domain : x ∈ D.domain
  radius : 0.12 < R x
  p : D.p x ∈ Ioo 0.24 0.4
  ret_abs : |D.ret x| < 2
  ret_le : D.ret x ≤ D.δ / 2
  depth : D.depth x ∈ Ioo (-100 * D.ε) 0.51
  harbor {u} : D.ret x < u → D.port x ∈ harbor u
  native (ho : 0 < D.omg x) :
    D.Physical x ∧ 2 - 2 * D.δ < R (D.native x)
  coeff {b} : b ∈ Icc 0 1 → D.coeff b x ∈ Ioo (-500 * D.ε ^ 3) 0.4

/-- Bottom radius at retarded time u. -/
def capRad (u : ℝ) : ℝ :=
  (2 / ((4 + D.cap) ^ 2 - (D.cap - u) ^ 2)) * (D.cap - u)

/-- Read-off at bottom and native-horizontal correspondence. -/
structure GroundFacts : Prop where
  chart (x) : ChartAt D.floor D.unFloor x
  floor_eq (x) : D.native (tx 0 x) = tx D.cap (D.floor x)
  floor_rad (x) : rad (D.floor x) = rad x / D.omg (tx 0 x)
  above (x) : D.Physical (tx 0 x)
  omg (x) : 0.05 < D.omg (tx 0 x)
  defining (x) : D.defining =ᶠ[𝓝 (tx 0 x)] (fun _ => 1)
  ret (x) : D.ret (tx 0 x) = D.cap - rad (D.floor x)
  unFloor_eq {y} : rad y < 4 + D.cap →
    D.floor (D.unFloor y) = y ∧
    D.unNative (tx D.cap y) = tx 0 (D.unFloor y)
  unFloor_small {y} : rad y ≤ D.cap + 0.1 → rad (D.unFloor y) < 0.27
  phase_le {u} : u ∈ Icc (-0.1) 0.1 → ∀ x,
    D.phase (tx 0 x) ≤ label u ↔ D.capRad u ≤ rad x
  phase_lt {u} : u ∈ Icc (-0.1) 0.1 → ∀ x,
    D.phase (tx 0 x) < label u ↔ D.capRad u < rad x
  capRad {u} : u ∈ Icc (-0.1) 0.1 → D.capRad u ∈ Ioo 0.1 0.2

/-- Kinematics around the peel time. -/
structure PeelFacts : Prop where
  star : D.star ∈ Ioo 0.04 0.05
  star_phase {x} : x 0 = D.star → R x = 0.15 →
    x ∈ slab ∧ D.phase x = 0 ∧ D.mark x = 0
  /-- In (t,phase) the native r=3 surface is slanted quantitatively. -/
  mark {x} : x ∈ D.early →
    ∃ a ∈ Ioo 0.1 10, ∃ b ∈ Ioo 0.01 10,
      D.mark x = a * (x 0 - D.star) - b * D.phase x
  positive {x} : x ∈ slab → x 0 ≤ 0.05 →
    D.Physical x ∧ 0.025 < D.omg x

/-- Read-off for model metrics. -/
structure ModelFacts : Prop where
  flat : ContDiff ℝ ∞ D.flat
  positive {x} : x ∈ slab → Sliced (D.flat x) ∧ D.flat x 0 0 < 0
  vaidya {x b} : x ∈ D.early → b ∈ Icc 0 1 →
    Sliced (D.vaidya b x) ∧ D.vaidya b x 0 0 < 0
  /-- Gate levels are null at k=0, quantitatively spacelike for k>0.
  Compare squares in base conformal gauge. -/
  gate {x b k} : x ∈ D.early → b ∈ Icc 0 1 → k ∈ Icc 0 0.01 →
    D.factor x ^ 2 * bil (D.vaidya b x)⁻¹ (D.dgate k x) (D.dgate k x)
      ∈ Icc (-3 * k) (-k)
  native_flat {x} : D.omg x ≠ 0 →
    D.fromNative (fun _ => eta 4) x = D.flat x
  end_vaidya {x} (b) : x ∈ D.domain →
    D.fromEnd (vaidyaEnd b) x = D.vaidya b x
  schwarzschild {x} : x ∈ D.domain → 0 < D.omg x →
    D.fromNative Align.schw x = D.vaidya 1 x

/-- Facts assembled per deck. -/
structure Geometry : Prop where
  early {x} : x ∈ D.early → D.EarlyFacts x
  ground : D.GroundFacts
  peel : D.PeelFacts
  model : D.ModelFacts

  /- basic geometry -/
  lapse (r) : D.lapse r ∈ Ioo 0.6 1.4
  slope {x} : x ∈ slab → D.slope x ∈ Icc (-1 + D.ε ^ 2) 0
  cd_T : ContDiff ℝ ∞ D.T
  jac_base (x a) :
    jacmat D.base x *ᵥ a =
      tx (D.lapse (R x) * a 0 + D.slope x * (dir (sp x) ⬝ᵥ sp a)) (sp a)
  base (x) : ChartAt D.base D.unBase x
  base_unBase (y) : D.base (D.unBase y) = y
  base_slab (x) :
    x ∈ slab ↔ D.T x ∈ Icc (D.bottom (R x)) (D.top (R x)) ∧ R x ≤ 0.29

  /- factors -/
  cd_omg : ContDiff ℝ ∞ D.omg
  cd_factor : ContDiff ℝ ∞ D.factor
  cd_defining : ContDiff ℝ ∞ D.defining
  factor_pos (x) : 0 < D.factor x
  factor_small {x} : D.omg x ≤ 0.01 → D.factor x = 1
  defining_large {x} : 0.02 ≤ D.omg x → D.defining x = 1
  dense (x) : x ∈ closure {y | D.defining y ≠ 0}

  /- chart operations -/
  open_domain : IsOpen D.domain
  port {x} : x ∈ D.domain → ChartAt D.port D.dock x
  port_v {x} : x ∈ D.domain → Align.v (D.port x) = D.depth x
  dock {z} : z ∈ harbor 2 → D.dock z ∈ D.domain ∧ D.port (D.dock z) = z
  native {x} : D.omg x ≠ 0 → ChartAt D.native D.unNative x
  ret {x} : D.Physical x →
    D.ret x = D.native x 0 - R (D.native x)
  label_ret {x} : 0 < D.p x → D.ret x > -4 ∧ label (D.ret x) = D.phase x
  link {x} : x ∈ D.domain → 0 < D.omg x → Align.ef (D.port x) = D.native x
  fromEnd_scriPull {x} (g) : x ∈ D.domain → 0 < D.omg x →
    D.fromEnd (Align.scriPull g) x = D.fromNative g x

  /- gates -/
  continuous_phase : Continuous D.phase
  continuous_gate (k) : Continuous (D.gate k)
  cd_phase {x} : 0 < R x → ContDiffAt ℝ ∞ D.phase x
  cd_gate (k) {x} : 0 < R x → ContDiffAt ℝ ∞ (D.gate k) x
  dgate (k) {x} : 0 < R x →
    D.dgate k x = tx (D.lapse (R x)) ((D.slope x - 1 + k) • dir (sp x))
  outer {x} : x ∈ slab → 0.27 ≤ R x →
    ∀ k ∈ Icc 0 0.01, D.gate k x < -0.03
  inner {x} : x ∈ slab → R x ≤ 0.1 →
    ∀ k ∈ Icc 0 0.01, 0.03 < D.gate k x
  cd_side {x} : x ∈ slab → ContDiffAt ℝ ∞ D.side x
  side_le {c} : c ∈ Icc 0 6 → ∀ x, (D.side x ≤ c ↔ D.gate 0.01 x ≤ c / 1000 - 0.02)
  side_lt {c} : c ∈ Icc 0 6 → ∀ x, (D.side x < c ↔ D.gate 0.01 x < c / 1000 - 0.02)
  side_eq {x} : D.side x ∈ Icc 0 6 →
    D.side =ᶠ[𝓝 x] fun y => 1000 * (D.gate 0.01 y + 0.02)
  side_far {x} : x ∈ slab → 0.27 ≤ R x → D.side x = -2

end Deck

class SlabAPI : Prop where
  geometry {D : Deck} : D.Good → D.Geometry
  compact_slab : IsCompact slab
  mono_label : StrictMonoOn label (Ioi (-4))
  scriPull_tailVar (p) {z} : 0 < Align.v z →
    Align.scriPull (tailVar p) z = tailEnd p z

lemma Deck.Good.geometry [SlabAPI] {D : Deck} (h : D.Good) :
    D.Geometry := SlabAPI.geometry h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Seed
