module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor.Power
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.BeltGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Swift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Deckhouse.NavWarp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Scale ledger

Throughout this directory we're proving `Motor.Theory`, with contract in
`Glide.Power`. We work at a general zoom, with magnitude `e.mag` valid with scale
weight `t` (can be zero, so scales responsible for no *price*, yet still as
small as will be needed for any particular finite number of inequalities).

Sections:

* Scale ledger: `Check`, `Started`, `Driven` for stages of the construction.
* Readout and coordinates, including the comparison assertion of `Works`.
* Geometry tests: bend and clearance.
* Directional location: momenta and inclination, `Spine.Signal`.

In this first section: the upfront smallness condition; width arithmetic; the first weak
tests on the input; size and domain bookkeeping for the annulus
`e.form P k m`. We'll also use the second weak tests (`Fueled` with
`Spark` to start, adding `Push` once tuned).

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix KArith

open Set Filter Function
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Swift

sb_fix_matrix

open Quay Ultra ZoomCalc
open ZoomCalc.Cart (size)

open Stage Engine

local notation "Z" => KV 2
local notation "X" => KV 4

section

section

variable [Zoom] {D : Magnitude} {t : ℝ}

lemma pow_neg (v : D.Valid t) (x : ℝ) : D.pow (-x) = (D.pow x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← v.add, neg_add_cancel, v.zero])

lemma pow_mul_nat (v : D.Valid t) (n : ℕ) (x : ℝ) : D.pow (n*x) = D.pow x ^ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using v.zero
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, v.add, ih, pow_succ]

/-- Estimate the order of magnitude even in the case of zero price. -/
structure Band (_v : D.Valid t) (x : K) (i j : ℝ) : Prop where
  le : x ≤ D.pow i
  ge : D.pow j ≤ x

namespace Band

variable {i j i' j' : ℝ} {x y : K} {v : D.Valid t}

lemma ofPow (v : D.Valid t) (i) : Band v (D.pow i) i i := ⟨le_rfl, le_rfl⟩
lemma one (v : D.Valid t) : Band v 1 0 0 := ⟨v.zero.ge, v.zero.le⟩

lemma pos (h : Band v x i j) : 0 < x := (v.pos _).trans_le h.ge

lemma lt (h : Band v x i j) (k : Band v y i' j') (e : j' < i) : x < y :=
  lt_of_le_of_lt h.le ((v.anti e).trans_le k.ge)

lemma mono (h : Band v x i j) (l : i' ≤ i) (r : j ≤ j') : Band v x i' j' :=
  ⟨h.le.trans (v.anti.antitone l), (v.anti.antitone r).trans h.ge⟩

lemma mul (h : Band v x i j) (k : Band v y i' j') :
    Band v (x*y) (i+i') (j+j') where
  le := by rw [v.add]; exact mul_le_mul h.le k.le k.pos.le (v.pos _).le
  ge := by rw [v.add]; exact mul_le_mul h.ge k.ge (v.pos _).le h.pos.le

lemma inv (h : Band v x i j) : Band v x⁻¹ (-j) (-i) where
  le := by rw [pow_neg v]; exact (inv_le_inv₀ h.pos (v.pos _)).mpr h.ge
  ge := by rw [pow_neg v]; exact (inv_le_inv₀ (v.pos _) h.pos).mpr h.le

lemma price (h : Band v x i j) : Price (t*i) x :=
  (v.exactPrice i).price.of_le h.pos.le h.le

lemma size (h : Band v x i j) {p} (l : -p ≤ i) (r : j ≤ p) : Pos (t*p) x :=
  let b := h.mono l r
  ⟨b.pos, (mul_neg t p) ▸ b.price, (mul_neg t p) ▸ b.inv.price⟩

lemma between (h : Band v x i j) {p} (l : -p ≤ i) (r : j ≤ p) :
    Between (D.pow (-p)) x :=
  let b := h.mono l r
  ⟨by rw [one_div, pow_neg v, inv_inv]; exact b.ge, b.le⟩

end Band

end

/-! ## Relaxed input -/

section
variable [Request] [Design] [Block] [Ridge] [Loop] (P : Pattern) [Zoom] (e : Engine)

/-- Closed version of `Interior`. -/
def Window (H x : K) : Prop := 1 ≤ H * x ∧ x ≤ H

structure Spark (H : K) (p₀ : K) : Prop where
  center : |p₀ - P.u.ref| ≤ P.u.wide / 200
  ut : Window H (e.boost.ut * e.mag.h / (e.belt P).len)
  uz : Window H (e.boost.uz * e.mag.h / (e.belt P).len)
  vz : Window H (e.boost.vz / e.mag.h / (e.belt P).len)
  slope : |3 * K.real (√3) * e.boost.uz - e.boost.ut| ≤ 0.001 * e.boost.ut
  ell {p} : Box P p 0 → |e.roll.ℓ p - 1| ≤ 0.01
  mean {p} : Box P p 0 → |e.roll.mean p 0 - 1| ≤ 0.01
  vel {p} : Box P p 0 → ∀ s, |s| ≤ 8 → |e.roll.vel p s 0 - 1| ≤ 0.01
  pos {p} : Box P p 0 → ∀ s, |s| ≤ 8 →
    1 ≤ K.real P.M * e.roll.A p s ∧ 1 ≤ K.real P.M * e.roll.ρ p s ∧
      1 ≤ K.real P.M * e.roll.ξ p s
  sample {p} : Box P p 0 → ∀ s ∈ P.net.points,
    |e.roll.A p (K.real s) - K.real (P.q.A s)| ≤ K.real P.net.δ ∧
    |e.roll.B p (K.real s) - K.real (P.q.B s)| ≤ K.real P.net.δ ∧
    |e.roll.ρ p (K.real s) - K.real (P.q.ρ s)| ≤ K.real P.net.δ ∧
    |e.roll.ξ p (K.real s) - K.real (P.q.ξ s)| ≤ K.real P.net.δ
  pose {p n} : Box P p n → ∀ s, |s| ≤ 8 →
    size (e.roll.z p n s - circle s) ≤ 1 / 10^7 ∧
    size (difZ (e.roll.z · n s) p 1 + K.real P.orient • circle s) ≤ 1 / 10^7 ∧
    size (difZ (e.roll.z p · s) n 1 - K.real P.orient • circle s) ≤ 1 / 10^7 ∧
    size (difZ (e.roll.z p n) s 1 - tangent s) ≤ 1 / 10^7
  disk (h : ¬ P.Main) {p} : Box P p 0 → ∀ s, |s| ≤ 8 →
    size (difZ (e.roll.zs p) s 1 + circle s) ≤ 1 / 10^7

structure Push (H : K) (m : Mark K) : Prop where
  right (h : P.Main) : Window H (m.Rmark / unitOff e.mag)
  left (h : P.Main) : Window H (m.Lmark / unitOff e.mag)
  bends (h : P.Main) {p s} : e.Near m.p₀ p →
    (|s| ≤ 2 * m.Rmark ∨ |s - K.pi| ≤ 2 * m.Lmark) →
    |e.roll.bend p s - e.mag.pow P.depth| ≤ e.mag.pow P.depth / 10^7
  bow (h : P.Main) {p} : e.Near m.p₀ p →
    ∀ s, 0 ≤ s → s ≤ 0.2 → e.roll.zs p s 0 ≤ e.mag.h
  rank {p} : |p - m.p₀| ≤ e.mag.pow (s 460) → e.mag.pow (s 450) ≤ |e.wr p|

variable {P e} {H p x : K} {m : Mark K}

omit [Request] [Design] [Block] [Ridge] [Loop] in
lemma window (h : Interior H x) : Window H x := ⟨h.1.le, h.2.le⟩

omit [Ridge] in
lemma spark (h : e.Lit P H p) : Spark P e H p where
  center := h.center.le
  ut := window h.ut
  uz := window h.uz
  vz := window h.vz
  slope := h.slope.le
  ell hp := (h.ell hp).le
  mean hp := (h.mean hp).le
  vel hp s hs := (h.vel hp s hs).le
  pos hp s hs :=
    let e := h.pos hp s hs
    ⟨e.1.le, e.2.1.le, e.2.2.le⟩
  sample hp s hs :=
    let e := h.sample hp s hs
    ⟨e.1.le, e.2.1.le, e.2.2.1.le, e.2.2.2.le⟩
  pose hp s hs :=
    let e := h.pose hp s hs
    ⟨e.1.le, e.2.1.le, e.2.2.1.le, e.2.2.2.le⟩
  disk d _ hp s hs := (h.disk d hp s hs).le

omit [Ridge] [Loop] in
lemma push_of_thrust (h : e.Thrust P H m) : Push P e H m where
  right r := window (h.right r)
  left r := window (h.left r)
  bends r _ _ hp hs := (h.bends r hp hs).le
  bow r _ hp s ha hb := (h.bow r hp s ha hb).le
  rank hp := (h.rank hp).le

end

section
variable [Zoom] {C H x : K}

lemma Window.between (h : Window H x) (e : 0 < H) : Between H x :=
  ⟨(div_le_iff₀' e).mpr h.1, h.2⟩

lemma larger (h : Between H x) (e : 0 < H) (a : H ≤ C) : Between C x :=
  ⟨(one_div_le_one_div_of_le e a).trans h.1, h.2.trans a⟩

lemma by_inverse {x : K} (l : 0 < x) (u : x ≤ H) (v : x⁻¹ ≤ H) : Between H x :=
  ⟨by rw [one_div]; exact (inv_le_comm₀ (l.trans_le u) l).mpr v, u⟩

lemma tiny_constant (big : 10^8 ≤ H) (hx : 1/10^8 ≤ x ∧ x ≤ 10^8) :
    Between H x :=
  larger hx (by karith) big

end

/-! ## Widths

`gate` is order of magnitude for the door. -/

namespace Pattern
variable [Request] [Design] [Block] (P : Pattern) (k : Mode)

def gate : ℝ :=
  if P.Main then (if k = .bare then 3*hVal else s 578) else 0

lemma depth_range : 0 ≤ P.depth ∧ P.depth ≤ 2*hVal := by
  unfold depth
  split <;> price []

lemma gate_nonneg : 0 ≤ P.gate k := by
  unfold gate
  split
  · split <;> price []
  exact le_rfl

lemma gate_main (hm : P.Main) : 3*hVal ≤ P.gate k := by
  rw [gate, ite_eq_left hm]; split <;> price []

lemma gate_quiet : P.gate k + 100 < P.quiet k := by
  cases k <;> by_cases h : P.Main <;> simp only [gate, quiet, h, ↓reduceIte, reduceCtorEq] <;>
    price []

lemma quiet_big : 5*hVal ≤ P.quiet k := by
  cases k
  · exact le_rfl
  rw [quiet]
  split <;> price []

lemma quiet_rank : (s 460 : ℝ) < P.quiet .final := by
  rw [quiet]
  split <;> price []

lemma quiet_width : P.quiet k ≤ P.width k := by
  cases k
  · change 5*hVal ≤ (s 404 : ℝ)
    price []
  cases h : P.lane <;>
    simp only [quiet, width, rollWidth, inputWidth, Main, h, ↓reduceIte, reduceCtorEq] <;> price []

lemma roll_lo : 0 < P.rollWidth k := by
  cases k
  · change 0 < (s 282 : ℝ)
    price []
  cases h : P.lane <;> simp only [rollWidth, inputWidth, h] <;> price []

lemma roll_width : P.rollWidth k ≤ P.width k := by
  cases k
  · change (s 282 : ℝ) ≤ (s 404 : ℝ)
    price []
  · exact le_rfl

lemma width_big : 5*hVal ≤ P.width k :=
  (P.quiet_big k).trans (P.quiet_width k)

lemma width_cost : 10^29 * P.width k ≤ P.cost k := by
  cases k
  · change 10^29 * (s 404 : ℝ) ≤ (s 410 : ℝ)
    price []
  cases h : P.lane <;>
    simp only [cost, width, rollWidth, inputWidth, annWidth, h] <;> price []

lemma cost_bound : 100*P.cost k < (s 600 : ℝ) := by
  cases k
  · change 100 * (s 410 : ℝ) < (s 600 : ℝ)
    price []
  cases h : P.lane <;> simp only [cost, annWidth, h] <;> price []

end Pattern

/-! ## Smallness threshold -/

private lemma fold_ge {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 1 := by
  induction l with
  | nil => cases hx
  | cons _ _ ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_max_left ..
    exact le_max_of_le_right (ih hx)

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]

def billList (P : Pattern) (H : ℝ) : List ℝ :=
  [10^8, H, P.M, P.net.C, P.net.δ⁻¹, P.u.W⁻¹, |P.u.P| + 1,
    Loop.L P.lane, (Loop.L P.lane)⁻¹,
    |Loop.r P.lane| + 20 * Loop.L P.lane,
    Belt.Geometry.small.choose⁻¹,
    Board.Theory.protocol.δ⁻¹, Wing.Theory.δ⁻¹]

def bill (P : Pattern) (H : ℝ) : ℝ :=
  (billList P H).foldr max 1 + 1

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

lemma below {x} (hx : x ∈ billList P H) : K.real x < Ω :=
  K.real_strictMono ((fold_ge hx).trans_lt (lt_add_one _))

lemma big (P : Pattern) (H : ℝ) : 10^8 ≤ K.real (bill P H) := by
  have g := (below (P := P) (H := H) (x := 10^8) (by exact .head _)).le
  rw [map_pow, map_ofNat] at g
  exact g

section

structure Check (P : Pattern) (H t : ℝ) (e : Engine) (k : Mode) : Prop where
  pat : P.Valid
  bound : 1 ≤ K.real H
  fuel : e.Fueled P t k
  tiny : e.mag.pow 1 ≤ (K.real (bill P H))⁻¹

structure Started (P : Pattern) (H t : ℝ) (e : Engine) (k : Mode) (m : Mark K) : Prop
    extends Check P H t e k where
  spark : Spark P e (K.real H) m.p₀

structure Driven (P : Pattern) (H t : ℝ) (e : Engine) (k : Mode) (m : Mark K) : Prop
    extends Started P H t e k m where
  thrust : Push P e (K.real H) m
  center : |m.pdag - m.p₀| ≤ e.mag.pow (P.quiet k) / 8

end

namespace Check
variable (h : Check P H t e k)
include h

lemma mag : e.mag.Valid t := h.fuel.mag
lemma wgt : 0 ≤ t := h.mag.weight

-- Dot methods for the bill (independent of the fuel).

set_option linter.unusedSectionVars false in
lemma below {x} (hx : x ∈ billList P H) : K.real x < Ω := Motor.below hx
set_option linter.unusedSectionVars false in
lemma big : 10^8 ≤ Ω := Motor.big P H
lemma one : 1 ≤ Ω := (by karith : (1:K) ≤ 10^8).trans h.big
lemma pos : 0 < Ω := zero_lt_one.trans_le h.one

lemma Hle : H₀ ≤ Ω := (h.below (by simp [billList])).le
lemma Hpos : 0 < H₀ := zero_lt_one.trans_le h.bound
lemma m_le : M₀ ≤ Ω := (h.below (by simp [billList])).le
lemma m_one : 1 ≤ M₀ := by simpa using K.real_strictMono.monotone h.pat.one_le
lemma w_pos : 0 < P.u.wide := by simpa [Pin.wide] using K.real_strictMono h.pat.tiny.1
lemma w_small : P.u.wide ≤ 1/100 := by
  have q := K.real_strictMono h.pat.tiny.2
  rw [map_div₀, map_one, map_pow, map_ofNat] at q
  exact q.le.trans (by karith)

lemma enough {δ : ℝ} (hp : 0 < δ) (hb : δ⁻¹ ∈ billList P H) :
    e.mag.pow 1 < K.real δ := by
  refine h.tiny.trans_lt ((inv_lt_comm₀ h.pos ?_).mpr ?_)
  · simpa using K.real_strictMono hp
  · simpa using h.below hb

lemma wing : e.mag.pow 1 < K.real Wing.Theory.δ := h.enough Wing.Theory.pos (by simp [billList])
lemma board : e.mag.pow 1 < K.real Board.Theory.protocol.δ :=
  h.enough Board.Theory.pos (by simp [billList])

lemma geo : (a).Regular (t * DVal) :=
  Belt.Geometry.small.choose_spec.2 _ _ h.mag
    ((h.mag.anti (by price [] : 1 < εVal)).trans (h.enough
      Belt.Geometry.small.choose_spec.1 (by simp [billList]))).le

lemma budget_roll : 0 ≤ t * P.rollWidth k := mul_nonneg h.wgt (P.roll_lo k).le
lemma budget_input : t * P.rollWidth k ≤ t * P.width k :=
  mul_le_mul_of_nonneg_left (P.roll_width k) h.wgt
lemma budget_board : t * P.width k ≤ w P t k := by
  unfold w Board.cost
  karith [h.budget_roll.trans h.budget_input]
lemma budget_wing : w P t k ≤ Wing.cost (w P t k) := by
  unfold Wing.cost
  karith [(h.budget_roll.trans h.budget_input).trans h.budget_board]
lemma budget_final : Wing.cost (w P t k) ≤ t * P.cost k := by
  unfold Wing.cost w Board.cost
  karith [mul_le_mul_of_nonneg_left (P.width_cost k) h.wgt]

lemma band (x) : Band h.mag (e.mag.pow x) x x := .ofPow ..

lemma small_band {x} (hx : Between Ω x) : Band h.mag x (-1) 1 where
  le := by rw [pow_neg h.mag]; exact hx.2.trans ((le_inv_comm₀ h.pos (h.mag.pos _)).mpr h.tiny)
  ge := h.tiny.trans (by simpa only [one_div] using hx.1)

lemma num (x : K) (hx : 1/10^8 ≤ x ∧ x ≤ 10^8 := by constructor <;> karith) :
    Band h.mag x (-1) 1 :=
  h.small_band (tiny_constant h.big hx)

lemma huge : Band h.mag Ω (-1) 1 :=
  h.small_band ⟨(one_div_le_one_div_of_le zero_lt_one h.one).trans (by simpa using h.one), le_rfl⟩

lemma wide_ok : Between Ω P.u.wide :=
  by_inverse h.w_pos (h.w_small.trans (by karith [h.big])) (by
    rw [Pin.wide, ← map_inv₀]
    exact (h.below (by simp [billList])).le)

lemma wide : Band h.mag P.u.wide (-1) 1 := h.small_band h.wide_ok

lemma len : Band h.mag (a).len (DVal-1) (DVal+1) := by
  have pos : 0 < K.real (Loop.L P.lane) :=
    pos_of_mul_pos_right h.geo.len_pos (h.mag.pos _).le
  exact (h.band _).mul <| h.small_band <|
    by_inverse pos (h.below (by simp [billList])).le (by
      rw [← map_inv₀]
      exact (h.below (by simp [billList])).le)

lemma box_more {p n} (hp : Box P p n) : P.more.Room p n := by
  have q : P.more.wide = 2*P.u.wide := by
    change K.real (2 * _) = _
    rw [map_mul, map_ofNat]; rfl
  have u : 100*P.u.wide < 100*P.more.wide := by rw [q]; karith [h.w_pos]
  exact ⟨hp.1.trans_lt u, hp.2.trans_lt u⟩

lemma more {p n} (hp : P.u.Room p n) : P.more.Room p n :=
  h.box_more ⟨hp.1.le, hp.2.le⟩

lemma room {p} (hp : P.u.Range p) : P.u.Room p 0 :=
  ⟨lt_of_lt_of_le hp (by karith [h.w_pos]), by rw [abs_zero]; karith [h.w_pos]⟩

lemma box {p} (hp : P.u.Range p) : Box P p 0 :=
  ⟨(h.room hp).1.le, (h.room hp).2.le⟩

lemma ofWindow {x} (hx : Window H₀ x) : Band h.mag x (-1) 1 :=
  h.small_band (larger (hx.between h.Hpos) h.Hpos h.Hle)

end Check

namespace Started

variable (h : Started P H t e k m)
include h

lemma boost {x} (hx : Window H₀ (x * e.mag.h / (a).len)) :
    Band h.mag x (εVal-2) (εVal+2) := by
  have p := ((h.ofWindow hx).mul h.len).mul (h.band hVal).inv
  rw [div_mul_cancel₀ _ h.len.pos.ne', mul_inv_cancel_right₀ (h.mag.pos _).ne'] at p
  exact p.mono (by price []) (by price [])

lemma ut : Band h.mag e.boost.ut (εVal-2) (εVal+2) := h.boost h.spark.ut
lemma uz : Band h.mag e.boost.uz (εVal-2) (εVal+2) := h.boost h.spark.uz

lemma vz : Band h.mag e.boost.vz (εVal+2*hVal-2) (εVal+2*hVal+2) := by
  have p := ((h.ofWindow h.spark.vz).mul h.len).mul (h.band hVal)
  rw [div_mul_cancel₀ _ h.len.pos.ne', div_mul_cancel₀ _ (h.mag.pos _).ne'] at p
  exact p.mono (by price []) (by price [])

lemma center_bound : |m.p₀| ≤ Ω := by
  have v := h.below (x := |P.u.P| + 1) (by simp [billList])
  rw [map_add, map_one, abs_eq_max_neg, K.real_strictMono.monotone.map_max,
    map_neg, ← abs_eq_max_neg] at v
  rw [← sub_add_cancel m.p₀ P.u.ref]
  change |P.u.ref| + 1 < _ at v
  exact (abs_add_le ..).trans (by karith [v, h.spark.center, h.w_small])

lemma ref_close : |m.p₀ - P.u.ref| < P.u.wide / 100 := by
  karith [h.spark.center, h.w_pos]

lemma near : Band h.mag (b).near (4*hVal) (4*hVal) := by
  change Band _ (_ ^ 4) _ _
  have e' := pow_mul_nat h.mag 4 hVal
  norm_num only [Nat.cast_ofNat] at e'
  rw [← e']
  exact h.band _

lemma quiet : Band h.mag (b).quiet (P.quiet k) (P.quiet k) := h.band _
lemma depth : Band h.mag (b).a P.depth P.depth := h.band _

lemma door_main (hm : P.Main) : (A).door = e.mag.pow (P.gate k) := by
  change (if P.Main then _ else _) = _
  rw [ite_eq_left hm, Pattern.gate, ite_eq_left hm]
  split
  · simpa using (pow_mul_nat h.mag 3 hVal).symm
  · rfl

lemma door : Band h.mag (A).door (P.gate k - 1) (P.gate k + 1) := by
  by_cases hm : P.Main
  · rw [h.door_main hm]
    exact (h.band _).mono (by karith) (by karith)
  · change Band _ (if P.Main then _ else _) _ _
    rw [ite_eq_right hm, Pattern.gate, ite_eq_right hm, zero_sub, zero_add]
    exact h.num _

lemma depth_disk (hd : ¬ P.Main) : (b).a = 1 := by
  change e.mag.pow P.depth = _
  rw [Pattern.depth, ite_eq_right hd, h.mag.zero]

set_option linter.unusedSectionVars false in
lemma orient : (b).orient = if P.Main then -1 else 1 := by
  change K.real P.orient = _
  simp only [Pattern.orient]
  split <;> simp

lemma near_small : 10 * (b).near < P.u.wide :=
  ((h.num 10).mul h.near).lt h.wide (by price [])

lemma sizes : (b).Sizes (t * P.width k) := by
  have w := P.width_big k
  exact {
    width := h.budget_roll.trans h.budget_input
    wide := by
      change Pos 0 (K.real P.u.W)
      exact ⟨h.w_pos, (neg_zero (G := ℝ)).symm ▸ Price.real _, by
        rw [neg_zero, ← map_inv₀]; exact Price.real _⟩
    wide_small := h.w_small
    near := h.near.size (by price [w]) (by price [w])
    near_small := h.near_small
    quiet := h.quiet.size
      (by price [w, P.quiet_big k]) (P.quiet_width k)
    quiet_small := ((h.num 10).mul h.quiet).lt h.near (by price [P.quiet_big k])
    p₀ := (Price.real _).of_abs_le (h.center_bound.trans (le_abs_self _))
    orient := by rw [h.orient]; split <;> simp
    «a» := h.depth.size (by price [w, P.depth_range]) (by price [w, P.depth_range])
    a_le := (h.mag.anti.antitone P.depth_range.1).trans h.mag.zero.le
    a_one := by
      rw [h.orient]
      split
      · norm_num
      · exact fun _ => h.depth_disk ‹_›
    len := h.len.size (by price [w]) (by price [w])
    len_small := h.len.lt (h.num (1/100)) (by price [])
    red := by change K.real _ = _; rw [← K.sqrt_real, map_ofNat]
    ut := h.ut.size (by price [w]) (by price [w])
    uz := h.uz.size (by price [w]) (by price [w])
    vz := h.vz.size (by price [w]) (by price [w])
  }

lemma rig : Rig P.u a b (t * P.width k) where
  sizes := h.sizes
  prices := ⟨t, h.mag, mul_le_mul_of_nonneg_left (by price [P.width_big k]) h.wgt⟩
  len := rfl
  orient := h.orient
  depth := by
    split
    · change e.mag.pow P.depth = _
      rw [Pattern.depth, ite_eq_left (by assumption)]
    exact h.depth_disk ‹_›
  near := rfl
  tiny := h.pat.tiny
  wide := rfl
  center := h.ref_close

lemma range' {p} (hp : |p-m.p₀| ≤ P.u.wide) : P.u.Range p :=
  (abs_sub_le _ m.p₀ _).trans_lt (by karith [hp, h.ref_close, h.w_pos])

lemma range {p} (hp : (b).Wide p) : P.u.Range p :=
  h.range' (le_of_lt hp)

lemma cabin {p n} (hp : e.Near m.p₀ p) (hn : |n| ≤ (b).near) : P.u.Small p n := by
  change _ ≤ (b).near at hp
  exact ⟨(abs_sub_le _ m.p₀ _).trans_lt (by karith [hp, h.ref_close, h.near_small, h.w_pos]),
    by karith [hn, h.near_small, h.w_pos]⟩

lemma wide_near {p} (hp : e.Near m.p₀ p) : (b).Wide p :=
  lt_of_le_of_lt («b» := (b).near) hp (by
    change _ < P.u.wide
    karith [h.near_small, h.w_pos])

lemma wide_of_near {p} (hp : (b).Near p) : (b).Wide p := h.wide_near (le_of_lt hp)

lemma wide_rank {p} (hp : |p-m.p₀| ≤ e.mag.pow (s 460)) : (b).Wide p :=
  hp.trans_lt ((h.band _).lt h.wide (by price []))

lemma wide_quiet {p} (hp : (b).Quiet p) : (b).Wide p :=
  lt_trans hp (h.quiet.lt h.wide (by price [P.quiet_big k]))

lemma room_wide {p} (hp : (b).Wide p) : P.u.Room p 0 := h.room (h.range hp)

end Started

namespace Driven

variable (h : Driven P H t e k m)
include h

lemma offset_band {x} (hx : Window H₀ (x / unitOff e.mag)) :
    Band h.mag x (0.95*hVal-1) (0.95*hVal+1) := by
  have r := (h.ofWindow hx).mul (h.band (0.95*hVal))
  unfold unitOff at r
  rw [div_mul_cancel₀ _ (h.mag.pos _).ne'] at r
  exact r.mono (by karith) (by karith)

lemma right (hm : P.Main) : Band h.mag m.Rmark (0.95*hVal-1) (0.95*hVal+1) :=
  h.offset_band (h.thrust.right hm)

lemma left (hm : P.Main) : Band h.mag m.Lmark (0.95*hVal-1) (0.95*hVal+1) :=
  h.offset_band (h.thrust.left hm)

lemma door_pos : Pos (w P t k) (A).door :=
  (h.door.size (by price [P.gate_nonneg k, P.width_big k])
    (by price [P.gate_quiet k, P.quiet_width k])).mono h.budget_board

lemma quiet_door : (A).quiet < (A).door :=
  h.quiet.lt h.door (by price [P.gate_quiet k])

set_option linter.unusedSectionVars false in
lemma offsets_main (hm : P.Main) : (A).offR = m.Rmark ∧ (A).offL = m.Lmark :=
  ⟨ite_eq_left hm, ite_eq_left hm⟩

set_option linter.unusedSectionVars false in
lemma offsets_disk (hd : ¬ P.Main) : (A).offR = 0.004 ∧ (A).offL = 0.004 :=
  ⟨ite_eq_right hd, ite_eq_right hd⟩

lemma offsets :
    (10*(A).door < (A).offR ∧ (A).offR < 1/100) ∧
    (10*(A).door < (A).offL ∧ (A).offL < 1/100) := by
  by_cases hm : P.Main
  · rw [(h.offsets_main hm).1, (h.offsets_main hm).2]
    have both {x} (hx : Band h.mag x (0.95*hVal-1) (0.95*hVal+1)) :
        10*(A).door < x ∧ x < 1/100 :=
      ⟨((h.num 10).mul h.door).lt hx (by price [P.gate_main k hm]),
        hx.lt (h.num (1/100)) (by price [])⟩
    exact ⟨both (h.right hm), both (h.left hm)⟩
  · rw [(h.offsets_disk hm).1, (h.offsets_disk hm).2,
      show (A).door = 0.0001 from ite_eq_right hm]
    norm_num

lemma coarse : (A).Coarse (major e.mag) := by
  have q : P.quiet k ≤ (s 600 : ℝ) := by
    price [P.width_cost k, P.cost_bound k, P.quiet_width k, P.width_big k]
  have d := h.door.between (p := s 600) (by price [P.gate_nonneg k]) (by price [P.gate_quiet k, q])
  have both {x} (hx : 10*(A).door < x ∧ x < 1/100) : Between (major e.mag) x :=
    ⟨d.1.trans (by karith [hx.1, h.door.pos]), hx.2.le.trans
      ((h.num (1/100)).between (by price []) (by price [])).2⟩
  exact {
    len := h.len.between (by price []) (by price [])
    «a» := h.depth.between (by price [P.depth_range]) (by price [P.depth_range])
    wide := h.wide.between (by price []) (by price [])
    near := h.near.between (by price []) (by price [])
    quiet := h.quiet.between (by price [P.quiet_big k]) q
    door := d
    offR := both h.offsets.1
    offL := both h.offsets.2
    ut := h.ut.between (by price []) (by price [])
    uz := h.uz.between (by price []) (by price [])
    vz := h.vz.between (by price []) (by price [])
  }

lemma offsets_small (hm : P.Main) :
    (A).offR ≤ K.real P.net.δ ∧ (A).offL ≤ K.real P.net.δ := by
  have e' := h.enough h.pat.net.δ_pos (by simp [billList])
  rw [(h.offsets_main hm).1, (h.offsets_main hm).2]
  exact ⟨(((h.right hm).lt (h.band 1) (by price [])).trans e').le,
    (((h.left hm).lt (h.band 1) (by price [])).trans e').le⟩

end Driven

lemma tiny_at_base (P : Pattern) (H : ℝ) (he : e.mag = .base) :
    e.mag.pow 1 < (K.real (bill P H))⁻¹ := by
  have hp : 0 < K.real (bill P H) := by karith [big P H]
  have low := (Price.real _).inv hp.ne'
  rw [neg_zero] at low
  have l := (((ExactPrice.mon 1).price).high zero_lt_one).abs_lt low
  rw [abs_of_pos (mon_pos _), abs_of_pos (inv_pos.mpr hp)] at l
  rw [he]
  exact l

lemma ignition (hv : P.Valid) (hh : 1 ≤ H) (he : e.mag = .base) (hf : e.Fueled P t k)
    (hs : e.Lit P H₀ m.p₀) : Started P H t e k m :=
  ⟨⟨hv, by simpa using K.real_strictMono.monotone hh, hf, (tiny_at_base _ _ he).le⟩,
    spark hs⟩

end

/-!
# Readout and coordinates

Still without using the post-tuning tests or vacuum, turn the loop
information into annular coordinates (via the `Board` contract).
Check how the orbit data are being read off the annulus, also with
an eye to bootstrap at a general zoom.

We'll also do comparisons at the block zoom.

-/

section

section
variable [Zoom]

lemma abs_near {ι : Type} {l : Filter ι} {f : ι → K} {x r : K}
    (h : LimZ l f x) (hx : |x| < r) : ∀ᶠ i in l, |f i| < r := by
  obtain ⟨p, hp⟩ := exists_low (sub_pos.mpr hx).ne'
  filter_upwards [h.high p] with i hi
  have e := hi.abs_lt hp
  rw [abs_of_pos (sub_pos.mpr hx)] at e
  rw [← sub_add_cancel (f i) x]
  exact (abs_add_le ..).trans_lt (by karith [e])

lemma fold_turn (s : K) : ∃ t d, Turn d ∧ |t| ≤ 8 ∧ s = t+d := by
  obtain ⟨t, h, _, ht⟩ := Deckhouse.unwrap s 0
  rw [sub_zero] at ht
  exact ⟨t, _, h, by
    karith [ht, Deckhouse.size_sub (circle s) (circle 0),
      Deckhouse.circle_bound s, Deckhouse.circle_bound 0], by karith⟩

lemma tangent_turn (s) {d} (hd : Turn d) : tangent (s+d) = tangent s :=
  congrArg (fun z : Z => vec2 (-z 1) (z 0)) (Deckhouse.circle_turn s hd)

lemma read3 {p n s : K} {x y z : Hy ℝ} (hp : Reads p x) (hn : Reads n y) (hs : Reads s z) :
    Reads (vec3 p n s) (vec3 x y z) := by
  intro i; fin_cases i
  · exact hp
  · exact hn
  · exact hs

open OfScientific in
lemma sci {m : ℕ} {p : Bool} {n : ℕ} : Reads (ofScientific m p n : K) (ofScientific m p n) := by
  have h := Reads.real (ofScientific m p n)
  erw [NNRatCast.toOfScientific_def, map_nnratCast] at h
  exact h

end

section
variable {E F R S : Type} [Reps E R] [Reps F S] [Zero F]
variable {f : E → F} {g : Hy (R → S)} {U V : Set E}

lemma shadow_eq (h : ModelsOn f g U) {x} (hx : x ∈ U) : shadowExt g x = f x :=
  readExt_eq (h.reads hx (.rep _))

lemma restrict (h : ModelsOn f g U) (hv : V ⊆ U) : ModelsOn (shadowExt g : E → F) g V :=
  (h.congr fun _ hx => (shadow_eq h hx).symm).mono hv

end

/-! ## Periodic estimates in the orbit strip -/

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]

section

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

namespace Check

variable (h : Check P H t e k) {p n d : K}
include h

lemma loops (hp : P.u.Room p n) (hd : Turn d) : e.roll.Loops p n d :=
  h.fuel.loops (h.more hp) _ hd

lemma z_turn (hp : P.u.Room p n) (hd : Turn d) (s) :
    e.roll.z p n (s+d) = e.roll.z p n s :=
  congrArg bot2 (funext fun _ => h.loops hp hd _ _)

lemma zp_turn (hp : P.u.Room p n) (hd : Turn d) (s) :
    difZ (e.roll.z · n (s+d)) p 1 = difZ (e.roll.z · n s) p 1 :=
  difZ_congr ((abs_near (LimZ.id.sub (.const _)) hp.1).mono fun _ hp' =>
    h.z_turn ⟨hp', hp.2⟩ hd s) _

lemma zn_turn (hp : P.u.Room p n) (hd : Turn d) (s) :
    difZ (e.roll.z p · (s+d)) n 1 = difZ (e.roll.z p · s) n 1 :=
  difZ_congr ((abs_near LimZ.id hp.2).mono fun _ hp' =>
    h.z_turn ⟨hp.1, hp'⟩ hd s) _

lemma zs_turn (hp : P.u.Room p n) (hd : Turn d) (s) :
    difZ (e.roll.z p n) (s+d) 1 = difZ (e.roll.z p n) s 1 :=
  difZ_congr_line (.of_forall fun _ => by rw [add_right_comm, h.z_turn hp hd])

lemma zss_turn (hp : P.u.Room p 0) (hd : Turn d) (s) :
    difZ (e.roll.zs p) (s+d) 1 = difZ (e.roll.zs p) s 1 :=
  difZ_congr_line (.of_forall fun _ => by rw [add_right_comm]; exact h.zs_turn hp hd _)

lemma bend_turn (hp : P.u.Room p 0) (hd : Turn d) (s) :
    e.roll.bend p (s+d) = e.roll.bend p s :=
  congrArg₂ detPair (h.zss_turn hp hd _) (h.zs_turn hp hd _)

lemma link : Quay.Link P.u e.roll e.raw.roll where
  val f := (h.fuel.link.val f).mono (fun _ => h.more)
  tame f := (h.fuel.link.tame f).mono (fun _ => h.more)
  symmetry := by
    filter_upwards [h.fuel.link.symmetry] with i hi
    intro p n hp
    have l : 100*P.u.W < 100*P.more.W := by change _ < 100*(2*_); karith [h.pat.tiny.1]
    exact hi p n ⟨hp.1.trans l, hp.2.trans l⟩

end Check

namespace Started
variable (h : Started P H t e k m) {p n : K}
include h

lemma vel (hp : P.u.Room p 0) (s) : |e.roll.vel p s 0 - 1| ≤ 0.01 := by
  obtain ⟨s, d, hd, hs, rfl⟩ := fold_turn s
  rw [show e.roll.vel p (s+d) 0 = e.roll.vel p s 0 from h.loops hp hd _ _]
  exact h.spark.vel ⟨hp.1.le, hp.2.le⟩ s hs

lemma positive (hp : P.u.Room p 0) (s) :
    1 ≤ M₀ * e.roll.A p s ∧ 1 ≤ M₀ * e.roll.ρ p s ∧ 1 ≤ M₀ * e.roll.ξ p s := by
  obtain ⟨s, d, hd, hs, rfl⟩ := fold_turn s
  simp only [Roll.A, Roll.ρ, Roll.ξ, show ∀ _ _, _ from h.loops hp hd]
  exact h.spark.pos ⟨hp.1.le, hp.2.le⟩ s hs

lemma follows : Follows P.u a b e.roll (t * P.width k) := by
  let eps : K := 1/10^7
  have close {p n} (hp : P.u.Room p n) (s) :
      size (e.roll.z p n s - circle s) ≤ eps ∧
      size (difZ (e.roll.z · n s) p 1 + (b).orient • circle s) ≤ eps ∧
      size (difZ (e.roll.z p · s) n 1 - (b).orient • circle s) ≤ eps ∧
      size (difZ (e.roll.z p n) s 1 - tangent s) ≤ eps := by
    obtain ⟨s, d, hd, hs, rfl⟩ := fold_turn s
    rw [h.z_turn hp hd, h.zp_turn hp hd, h.zn_turn hp hd, h.zs_turn hp hd,
      Deckhouse.circle_turn _ hd, tangent_turn _ hd]
    exact h.spark.pose ⟨hp.1.le, hp.2.le⟩ s hs
  exact {
    reg f := ((h.fuel.rate f).mono h.budget_input).restrict (fun _ => h.more)
    loops hp _ hd := h.loops hp hd
    rev hp := h.fuel.rev (h.more hp)
    box s hp := (h.fuel.retreat m).box (h.fuel.path s hp)
    pos s hp := (close hp s).1
    posP s hp := (close hp s).2.1
    posN s hp := (close hp s).2.2.1
    posT s hp := (close hp s).2.2.2
    private_loop hd p s hp := by
      change size (difZ (e.roll.zs p) s 1 + _) ≤ _
      obtain ⟨s, t, ht, hs, rfl⟩ := fold_turn s
      rw [h.zss_turn hp ht, Deckhouse.circle_turn _ ht]
      exact h.spark.disk hd ⟨hp.1.le, hp.2.le⟩ s hs
  }

lemma applied : Board.Applied Board.Theory.protocol P.u a b e.roll (t*P.width k)
    (e.raw.maps P) :=
  ⟨h.rig, h.follows, h.board, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    _, _, _, h.fuel.belt, h.fuel.boost, h.link, .of_forall rfl⟩

lemma home : Housing P.u a b e.roll (w P t k) := (Board.Theory.works h.applied).1
lemma fits : Board.Fits b (e.raw.maps P) P.u (w P t k) := (Board.Theory.works h.applied).2

lemma band_sub : (b).band ⊆ P.u.band := fun _ => h.range

lemma gauss_cabin : (b).gdom ⊆ P.u.cabin :=
  fun _ hp => h.cabin (le_of_lt hp.1) hp.2.le

lemma patch_chart {q} (hq : q ∈ P.u.band) : (b).chart q ∈ e.patch P :=
  ⟨_, h.fuel.path _ (h.room hq), _, _, (h.home.chart hq).symm⟩

lemma patch : (b).tube ⊆ e.patch P := by
  intro _ hx
  obtain ⟨_, hq, rfl⟩ := h.home.charted.onto hx
  exact h.patch_chart (h.band_sub hq)

end Started

/-! ## Orbit fields on the annulus -/

def strip (P : Pattern) : Set K := {p | P.u.Room p 0}
def surface (P : Pattern) : Set (K × K) := {x | P.u.Room x.1 0}

namespace Check
variable (h : Check P H t e k)
include h

lemma len_read : Reads (a).len e.raw.belt.len :=
  (h.fuel.belt.pow DVal).mul ((Reads.real (Loop.L P.lane)).congr
    (h.fuel.belt.lane.mono fun eq => congrArg _ eq.symm))

lemma read_flag {p n s : K} (hp : P.more.Room p n) {x y z : Hy ℝ}
    (hx : Reads p x) (hy : Reads n y) (hz : Reads s z) (f) :
    Reads (e.roll.val f (vec3 p n s)) (e.raw.roll.val f (vec3 x y z)) :=
  (h.fuel.link.val f).reads hp (read3 hx hy hz)

lemma read_axes : Reads e.boost.axes e.raw.boost.axes := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.fuel.boost.ut
  · exact Reads.zero
  · exact h.fuel.boost.uz
  · exact h.fuel.boost.vz

lemma read1 (f) : ModelsOn (fun p => e.roll.val f (vec3 p 0 0))
    (fun p => e.raw.roll.val f (vec3 p 0 0)) (strip P) :=
  fun _ hp _ hx => h.read_flag (h.more hp) hx .zero .zero f

lemma read2 (f) : ModelsOn (fun x => e.roll.val f (vec3 x.1 0 x.2))
    (fun x => e.raw.roll.val f (vec3 x.1 0 x.2)) (surface P) :=
  fun _ hp _ hx => h.read_flag (h.more hp) hx.fst .zero hx.snd f

lemma read_drift (i) : ModelsOn (fun p => (e.boost.axes *ᵥ e.roll.mean p) i)
    (fun p => (e.raw.boost.axes *ᵥ e.raw.roll.mean p) i) (strip P) :=
  fun _ hp _ hx => (h.read_axes.mulVec (fun _ => (h.read1 _).reads hp hx)).apply _

lemma read_vel : ModelsOn
    (fun x => stack2 (e.boost.axes *ᵥ top2 (e.roll.vel x.1 x.2)) (vec2 0 1))
    (fun x => stack2 (e.raw.boost.axes *ᵥ top2 (e.raw.roll.vel x.1 x.2)) (vec2 0 1))
    (surface P) := by
  intro x hp y hy i
  have vel : Reads (top2 (e.roll.vel x.1 x.2)) (top2 (e.raw.roll.vel y.1 y.2)) := by
    intro j
    fin_cases j <;> exact (h.read2 _).reads hp hy
  have r := h.read_axes.mulVec vel
  fin_cases i
  · exact r.apply 0
  · exact r.apply 1
  · exact Reads.zero
  · exact Reads.one

lemma couple : Wing.Couple P.u b e.roll where
  k s hp := shadow_eq h.read_vel (x := (_, s)) hp
  drift hp := by
    ext i
    fin_cases i
    · exact shadow_eq (h.read_drift 0) hp
    · exact shadow_eq (h.read_drift 1) hp
  ℓ hp := shadow_eq (h.read1 .ℓ) hp
  phi hp := shadow_eq (h.read1 .Φ) hp
  omega hp := shadow_eq (h.read1 .Ω) hp
  plane {p} hp := by
    simp only [Spine.plane, Roll.plane]
    congr 1
    · exact funext fun s => shadow_eq (h.read2 .A) (x := (p, s)) hp
    · exact funext fun s => shadow_eq (h.read2 .B) (x := (p, s)) hp
    · exact funext fun s => shadow_eq (h.read2 .C) (x := (p, s)) hp
    · exact funext fun s => shadow_eq (h.read2 .ρ) (x := (p, s)) hp
    · exact funext fun s => shadow_eq (h.read2 .ξ) (x := (p, s)) hp

end Check

lemma Started.pitch (h : Started P H t e k m) : (b).PitchRaw (t * P.cost k) (e.pitchR P) :=
  let q := h.fits.pitch
  let l := h.budget_wing.trans h.budget_final
  ⟨q.plain, q.model, q.rate.weaken (neg_le_neg l) l⟩

end

/-! ## For vacuum bootstrap -/

section

variable [Zoom] {P : Pattern} {H t : ℝ} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P Mode.final m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

namespace Started

variable (h : Started P H t e .final m)
variable {g : Hy MetricR} {r : Hy (Mark ℝ)} (w : e.Paper P t m g r)
local notation "raw" => e.write P g r

include h w

lemma metric_rate : RateZ (raw).gCart (b).tube (-(t*P.cost .final)) (t*P.cost .final) :=
  let l := h.budget_board.trans (h.budget_wing.trans h.budget_final)
  (w.rate.mono h.patch).weaken (neg_le_neg l) l

variable [TransferTheory]

-- Also needed on the patch, for derivatives.

set_option linter.unusedSectionVars false in
lemma metric_model : ModelsOn e.g g (e.patch P) := by
  rw [w.metric]
  exact restrict (w.rate.tame.models_shadowZ (B := KMat 4 4)) (Subset.refl _)

lemma ann_link : (A).Link raw := by
  have pitch_strip : (b).pitches ⊆ strip P := fun _ => h.room_wide
  have cyl_surf : (b).cyl ⊆ surface P := fun _ => h.room_wide
  exact {
    p₀ := w.mark.p₀
    wide := Reads.real _
    near := (h.fuel.belt.pow _).pow _
    quiet := h.fuel.belt.pow _
    orient := Reads.real _
    «a» := h.fuel.belt.pow _
    len := h.len_read
    red := Reads.real _
    ut := h.fuel.boost.ut
    uz := h.fuel.boost.uz
    vz := h.fuel.boost.vz
    gCart := (h.metric_model w).mono h.patch
    chart := h.fits.chart.mono h.band_sub
    pitch := h.fits.pitch.model
    ℓ := restrict (h.read1 .ℓ) pitch_strip
    τ := restrict (h.read_drift 0) pitch_strip
    dz := restrict (h.read_drift 1) pitch_strip
    Φ := restrict (h.read1 .Φ) pitch_strip
    «Ω» := restrict (h.read1 .Ω) pitch_strip
    unchart := h.fits.unchart
    k := restrict h.read_vel cyl_surf
    gauss := h.fits.gauss.mono h.gauss_cabin
    ungauss := h.fits.ungauss
    «A» := restrict (h.read2 .A) cyl_surf
    B := restrict (h.read2 .B) cyl_surf
    C := restrict (h.read2 .C) cyl_surf
    ρ := restrict (h.read2 .ρ) cyl_surf
    ξ := restrict (h.read2 .ξ) cyl_surf
    pdag := w.mark.pdag
    offR := by
      change Reads (P.R m) (P.R r)
      unfold Pattern.R
      by_cases hm : P.Main
      · simp only [ite_eq_left hm]; exact w.mark.R
      · simp only [ite_eq_right hm]; exact sci
    offL := by
      change Reads (P.L m) (P.L r)
      unfold Pattern.L
      by_cases hm : P.Main
      · simp only [ite_eq_left hm]; exact w.mark.L
      · simp only [ite_eq_right hm]; exact sci
    door := by
      change Reads (if P.Main then e.mag.pow (s 578 : ℝ) else 0.0001)
        (if P.Main then e.raw.belt.pow (s 578 : ℝ) else 0.0001)
      by_cases hm : P.Main
      · simp only [ite_eq_left hm]; exact h.fuel.belt.pow _
      · simp only [ite_eq_right hm]; exact sci
  }

lemma shadow : Ann.shadow raw = A := by
  have l := h.ann_link w
  have g_eq : shadowExt (raw).gCart = (A).gCart := w.metric.symm
  unfold Ann.shadow Spine.shadow
  rw [g_eq,
    readExt_eq l.p₀, readExt_eq l.wide, readExt_eq l.near, readExt_eq l.quiet,
    readExt_eq l.orient, readExt_eq l.a, readExt_eq l.len, readExt_eq l.red,
    readExt_eq l.ut, readExt_eq l.uz, readExt_eq l.vz,
    readExt_eq l.pdag, readExt_eq l.offR, readExt_eq l.offL, readExt_eq l.door]
  rfl

end Started
end

/-! ## Comparing annuli -/

section
omit [Wing.Theory]

variable {P : Pattern} {e e' : Engine} {k k' : Mode} {m m' : Mark K}
local notation "b" => Ann.toSpine (e.form P k m)
local notation "b'" => Ann.toSpine (e'.form P k' m')

section
omit [Belt.Geometry]

lemma range_of_runs (h : e.Runs P 1 k m) {p} (hp : (b).Wide p) : P.u.Range p := by
  change _ < P.u.wide at hp
  exact (abs_sub_le _ (b).p₀ _).trans_lt (by
    karith [hp, h.applied.rig.center, abs_nonneg (p-(b).p₀)])

lemma axes_of_runs (h : e.Runs P 1 k m) : Price 0 e.boost.axes := by
  have q {x} (hx : |x| ≤ 1) : Price 0 x := Price.one.of_abs_le (hx.trans (le_abs_self _))
  intro i j
  fin_cases i <;> fin_cases j
  · exact q h.ut
  · exact Price.zero
  · exact q h.uz
  · exact q h.vz

end

open Deckhouse

lemma comparison
    (s₁ : e.mag = .base) (s₂ : e'.mag = .base)
    (h : e.Runs P 1 k m) (h' : e'.Runs P 1 k' m')
    {r} (c : e.Close P e' r) : Comparison P b b' r := by
  have t₁ : e.belt P = .base P.lane := by rw [Engine.belt, s₁]
  have t₂ : e'.belt P = .base P.lane := by rw [Engine.belt, s₂]
  have geo := Belt.Geometry.base P.lane
  have close : Board.Close P.u e.roll e'.roll r :=
    by intro p s hp i; fin_cases i <;> exact c.close _ _ hp
  have room {p} (hp : (b).Wide p) : P.u.Room p 0 := by
    have q := range_of_runs h hp
    unfold Pin.Range at q
    have := abs_nonneg (p-P.u.ref)
    exact ⟨by karith [q, this], by rw [abs_zero]; karith [q, this]⟩
  have ax {x y : Z} (hx : Price r (x-y)) : Price r
      ((b).boost.axes *ᵥ x - (b').boost.axes *ᵥ y) := by
    change Price _ (e.boost.axes *ᵥ x - e'.boost.axes *ᵥ y)
    rw [← c.boost, ← Matrix.mulVec_sub]
    simpa only [zero_add] using (axes_of_runs h).mulVec hx
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have a' := h'.applied
    rw [t₂, ← t₁] at a'
    exact Board.Theory.compare h.applied a' r close
  · intro q hq hq'
    have u := room hq
    rw [h.ready.housing.chart (range_of_runs h hq), h'.ready.housing.chart
      (range_of_runs h' hq'), t₁, t₂]
    rw [price_size]
    have z := h.ready.follows.box (q 3) u
    have z' := h'.ready.follows.box (q 3) u
    rw [t₁] at z
    rw [t₂] at z'
    have lip := geo.send_lip (q 0) (q 1) (q 0) (q 1)
      ((geo.box_small z).le.trans (by karith)) ((geo.box_small z').le.trans (by karith))
    rw [sub_self, sub_self, abs_zero, max_self, mul_zero, zero_add] at lip
    have pl : Price 0 (Belt.base P.lane).len :=
      Price.one.of_le geo.len_pos.le (geo.len_le.trans (by karith))
    refine Price.of_le ?_ (size_pos _) lip
    simpa only [zero_add] using ((Price.ofNat 2).mul pl).mul (price_size.mp (close _ (q 3) u))
  · intro p t hp hp'
    have a := h.ready.housing.pose t (range_of_runs h hp)
    have a' := h'.ready.housing.pose t (range_of_runs h' hp')
    rw [t₁] at a
    rw [t₂] at a'
    rw [a, a']
    exact close _ _ (room hp)
  · intro p t hp hp'
    have v : Price r (top2 (e.roll.vel p t) - top2 (e'.roll.vel p t)) := by
      intro i; fin_cases i <;> exact c.close _ _ (room hp)
    rw [h.ready.couple.k t (room hp), h'.ready.couple.k t (room hp)]
    intro i
    fin_cases i
    · exact ax v 0
    · exact ax v 1
    · change Price r (0-0 : K); rw [sub_self]; exact Price.zero
    · change Price r (1-1 : K); rw [sub_self]; exact Price.zero
  · intro p hp _
    have u := room hp
    rw [h.ready.couple.phi u, h'.ready.couple.phi u,
      h.ready.couple.omega u, h'.ready.couple.omega u]
    refine ⟨c.close _ _ u, ?_, c.close _ _ u⟩
    have z : Price r (e.roll.mean p - e'.roll.mean p) := fun _ => c.close _ _ u
    have d := ax z
    rw [← h.ready.couple.drift u, ← h'.ready.couple.drift u] at d
    exact d 0

end
end

/-!
# Geometry tests

Calculations in meridian coordinates:

* Use the post-tuning tests at the equators (and everywhere, for
  private gliders). Get the bend condition for `Wing`.
* Also, on the main annulus, pitch transversality, slope bound
  for arch clearance, and gap on the rest of the loop (the `Bow` conditions).

-/

section

open Deckhouse

/-! ## Bend -/

section
variable [Zoom]

local notation "ε" => (1 / 10^7 : K)

lemma detPair_bound {v w : Z} {x y} (hv : size v ≤ x) (hw : size w ≤ y) :
    |detPair v w| ≤ 2 * (x*y) := by
  have g i j : |v i * w j| ≤ x*y := by
    rw [abs_mul]
    exact mul_le_mul ((entry _ _).trans hv) ((entry _ _).trans hw) (abs_nonneg _)
      ((size_pos _).trans hv)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (g _ _) (g _ _))

lemma tangent_len {w : Z} {s} (hw : size (w-tangent s) ≤ ε) : size w ≤ 2 := by
  have hb : size (tangent s) ≤ 1 := by
    refine size_bound ?_
    intro i
    fin_cases i
    · change |-s.sin| ≤ 1
      rw [abs_neg]; exact K.abs_sin_le_one _
    · exact K.abs_cos_le_one _
  rw [← sub_add_cancel w (tangent s)]
  exact (size_add ..).trans (by karith [hw, hb])

lemma detPair_circle {v w : Z} {s}
    (hv : size (v-circle s) ≤ ε) (hw : size (w-tangent s) ≤ ε) :
    |detPair v w - 1| ≤ 6*ε := by
  have h₁ := detPair_bound hv (tangent_len hw)
  have h₂ := detPair_bound (circle_bound s) hw
  rw [show detPair v w - 1 = detPair (v-circle s) w + detPair (circle s) (w-tangent s) from by
    unfold detPair
    simp [circle, tangent]
    karith [K.sin_sq_add_cos_sq s]]
  exact (abs_add_le ..).trans (by karith [h₁, h₂])

lemma detPair_neg {v z w : Z} {s}
    (hv : size (v+circle s) ≤ ε) (hz : size (z+circle s) ≤ ε)
    (hw : size (w-tangent s) ≤ ε) :
    |detPair v w - detPair z w| ≤ 8*ε := by
  have h : size (v-z) ≤ 2*ε := by
    rw [← add_sub_add_right_eq_sub v z (circle s)]
    exact (size_sub ..).trans (by karith [hv, hz])
  rw [show detPair v w - detPair z w = detPair (v-z) w by
    simp only [detPair, Pi.sub_apply]; karith]
  exact (detPair_bound h (tangent_len hw)).trans (by karith)

lemma period_turn : Turn (2*K.pi) := by
  rw [Turn, div_self two_pi_ne]
  exact ⟨1, (Reads.one).congr (.of_forall (by intro; simp))⟩

lemma near_offset {x y r : K} (h : |x-y| < r)
    (hy : y = r ∨ y = -r) : |x| ≤ 2*r := by
  refine abs_le.mpr ?_
  rcases abs_lt.mp h with ⟨l, u⟩
  rcases hy with rfl|rfl <;> constructor <;> karith [l, u]

lemma fold_pocket {B : Ann K} (ho : B.orient = -1) (hr : B.door < B.offR) (hl : B.door < B.offL)
    {f : K → K} (hf : ∀ s d, Turn d → f (s+d) = f s)
    {s} (hs : B.Pocket s) :
    ∃ u, f s = f u ∧ (|u| ≤ 2*B.offR ∨ |u-K.pi| ≤ 2*B.offL) := by
  rcases hs with hn | ⟨i, d, hd, hs⟩
  · exact False.elim (by karith [hn, ho] : False)
  rw [add_comm (B.center i), ← sub_sub] at hs
  have fd : f s = f (s-d) := by simpa using hf (s-d) d hd
  fin_cases i
  · exact ⟨_, fd, .inl (near_offset (hs.trans hr) (.inl rfl))⟩
  · exact ⟨_, fd, .inr (near_offset (by
      rw [sub_sub (s-d), ← sub_eq_add_neg]
      exact hs.trans hl) (.inr rfl))⟩
  · exact ⟨_, fd, .inr (near_offset (by
      rw [sub_sub (s-d)]
      exact hs.trans hl) (.inl rfl))⟩
  · exact ⟨s-d-2*K.pi, fd.trans (by simpa using hf (s-d-2*K.pi) _ period_turn),
      .inl (near_offset (by
        rw [sub_sub (s-d), ← sub_eq_add_neg]
        exact hs.trans hr) (.inr rfl))⟩

end
section

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

lemma Driven.bends (h : Driven P H t e k m) : Wing.Bends e.roll A (w P t k) where
  pdag := h.center
  door := h.door_pos
  quiet := h.quiet_door
  offR := h.offsets.1
  offL := h.offsets.2
  test {p s} hp hs := by
    have u := h.room_wide (h.wide_of_near hp)
    have hv := h.follows.posP s u
    have hw := h.follows.posT s u
    rw [h.orient] at hv
    by_cases hm : P.Main
    · rw [ite_eq_left hm, neg_one_smul, ← sub_eq_add_neg] at hv
      have det : |e.roll.poseDet p s - 1| ≤ 6*(1/10^7) := detPair_circle hv hw
      have neg : (A).orient = -1 := h.orient.trans (ite_eq_left hm)
      obtain ⟨s', hs', hu'⟩ := fold_pocket neg
        (by karith [h.offsets.1.1, h.door.pos]) (by karith [h.offsets.2.1, h.door.pos])
        (fun s d hd => h.bend_turn u hd s) hs
      rw [(h.offsets_main hm).1, (h.offsets_main hm).2] at hu'
      have test : |e.roll.bend p s - (A).a| ≤ (A).a / 10^7 := by
        rw [hs']; exact h.thrust.bends hm (le_of_lt hp) hu'
      refine (abs_sub_le _ (A).a _).trans ?_
      rw [abs_sub_comm (A).a, ← mul_sub_one, abs_mul, abs_of_pos h.depth.pos]
      karith [test, mul_le_mul_of_nonneg_left det h.depth.pos.le, h.depth.pos]
    · rw [ite_eq_right hm, one_smul] at hv
      rw [h.depth_disk hm, one_mul]
      exact (detPair_neg (h.follows.private_loop hm s u) hv hw).trans (by karith)

end

/-! ## Elementary one-dimensional geometry near the pole -/

section
variable [Zoom]

omit [Zoom] in
private lemma away_real {s : ℝ} (l : 0.19 ≤ s) (u : s ≤ 2*Real.pi - 0.19) :
    s.cos ≤ 0.985 := by
  have start : Real.cos 0.19 ≤ 0.985 := by
    apply (Real.cos_le_one_div_sqrt_sq_add_one (by karith [l, u])
        (by karith [l, u])).trans
    refine (div_le_iff₀ (by positivity)).mpr ?_
    karith [((Real.le_sqrt (by karith) (by positivity)).mpr (by karith) :
      1.017 ≤ √((0.19:ℝ)^2+1))]
  rcases le_total s Real.pi with h | h
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi (by karith) h l).trans start
  · rw [← Real.cos_two_pi_sub]
    exact (Real.cos_le_cos_of_nonneg_of_le_pi (by karith) (by karith [h])
      (by karith [u])).trans start

lemma away_cos {s : K} (l : 0.2 ≤ s) (u : s ≤ 2*K.pi - 0.2) : s.cos ≤ 0.985 := by
  apply (Reads.rep s).cos.le sci
  filter_upwards [sci.ev_lt (Reads.rep s) (by karith [l] : 0.19 < s),
    (Reads.rep s).ev_lt (((Reads.ofNat 2).mul .pi_const).sub sci)
      (by karith [u] : s < 2*K.pi-0.19)] with i h g
  exact away_real h.le g.le

lemma near_cos {s : K} (hs : |s| ≤ 0.2) : 0.98 ≤ s.cos ∧ s.cos ≤ 1 := by
  have h : 1 - s^2/2 ≤ s.cos :=
    (Reads.one.sub (((Reads.rep s).pow 2).div (.ofNat 2) (by norm_num))).le
      (Reads.rep s).cos (.of_forall Real.one_sub_sq_div_two_le_cos)
  exact ⟨by karith [h, pow_le_pow_left₀ (abs_nonneg _) hs 2, sq_abs s],
    (abs_le.mp (K.abs_cos_le_one s)).2⟩

lemma near_sin {s : K} (hs : |s| ≤ 0.2) : -0.2 ≤ s.sin ∧ s.sin ≤ 0.2 :=
  abs_le.mp ((show |s.sin| ≤ |s| by simpa using K.abs_sin_sub_sin_le s 0).trans hs)

variable [Request] [Design] [Block] [Ridge] [Loop] [ArcTheory] {a : Belt} {w : ℝ}

lemma polar_comp (h : a.Regular w) {z : K → Z} {x v} (hz : size (z x) ≤ 20)
    (hd : HasDifZ z x 1 v) :
    HasDifZ (fun t => a.toPolar (z t) 0) x 1
      (a.len * (a.mag.scaleR (a.x (z x) 0) * v 0)) ∧
    HasDifZ (fun t => a.toPolar (z t) 1) x 1 (a.len * (a.mag.rad⁻¹ * v 1)) := by
  have p : HolAt a.toPolar (z x) := ⟨_, h.toPolar_rate.hol _ hz⟩
  have d := p.hasDifZ_comp hd
  rw [(h.toPolar_hasDifZ hz v).difZ, Magnitude.merJac] at d
  constructor
  · simpa only [Pi.smul_apply, Matrix.mulVec_diagonal] using! d.apply 0
  · simpa only [Pi.smul_apply, Matrix.mulVec_diagonal] using! d.apply 1

lemma radius_gap [IntegrationTheory] (h : a.Regular w) {x y : Z}
    (hx : size x ≤ 20) (hy : size y ≤ 20) (g : x 0 ≤ y 0 - 0.01) :
    a.toPolar x 0 ≤ a.toPolar y 0 - 0.005 * a.len := by
  let z (t : K) := vec2 t 0
  have small : MapsTo z (Icc (x 0) (y 0)) {v | size v ≤ 20} := by
    intro t ht
    apply size_bound
    intro i
    fin_cases i
    · exact abs_le.mpr
        ⟨(abs_le.mp ((entry x 0).trans hx)).1.trans ht.1,
          ht.2.trans (abs_le.mp ((entry y 0).trans hy)).2⟩
    · change |(0:K)| ≤ _
      rw [abs_zero]; karith
  let scale (t) := a.mag.scaleR (a.x (z t) 0)
  have vel (t) (ht : t ∈ Ioo (x 0) (y 0)) :
      HasDifZ (fun s => a.toPolar (z s) 0) t 1 (a.len * (scale t * 1)) := by
    have dz : HasDifZ z t 1 (vec2 1 0) := by
      rw [hasDifZ_pi_iff]
      intro i
      fin_cases i
      · exact HasDifZ.id
      · exact HasDifZ.const 0
    exact (polar_comp h (small (Ioo_subset_Icc_self ht)) dz).1
  have lift : LiftsOn z (Icc (x 0) (y 0)) := by
    apply LiftsOn.pi
    intro i; fin_cases i
    · exact LiftsOn.id
    · exact LiftsOn.const 0
  obtain ⟨t, ht, eq⟩ := mean_valueZ (by karith [g])
    ((h.toPolar_rate.lifts.comp lift small).apply 0) vel
  have lo : 0.005 ≤ scale t * (y 0 - x 0) := by
    have q : 0.574 ≤ scale t := (h.scaleR_bounds (small (Ioo_subset_Icc_self ht))).1
    exact (by karith : (0.005:K) ≤ 0.574 * 0.01).trans
      (mul_le_mul q (by karith [g]) (by karith) (by karith [q]))
  change a.toPolar y 0 - a.toPolar x 0 = _ at eq
  karith [eq, mul_le_mul_of_nonneg_left lo h.len_pos.le]

end

/-! ## The bow -/

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

namespace Driven

variable (h : Driven P H t e k m) {p s : K}
local notation "z" => fun p s => e.roll.z p 0 s
local notation "sc" => fun p s => e.mag.scaleR ((Belt.x a (e.roll.z p 0 s)) 0)
local notation "iv" => (Magnitude.rad e.mag)⁻¹
local notation "L" => Belt.len a
include h

lemma z_small (hp : (b).Wide p) (s) : size (z p s) ≤ 20 :=
  (h.geo.box_small (h.follows.box s (h.room_wide hp))).le.trans (by karith)

lemma view (hp : (b).Wide p) (s) :
    (b).radius p s = (a).toPolar (z p s) 0 ∧
    (b).lat p s = (a).toPolar (z p s) 1 := by
  unfold Spine.radius Spine.lat
  rw [h.home.chart (h.range hp)]
  exact ⟨h.geo.srad_send _ _ (h.z_small hp s), h.geo.latitude_send _ _ (h.z_small hp s)⟩

lemma equator (hp : (b).Wide p) : (b).lat p 0 = 0 := by
  have r := (h.follows.rev (h.room_wide hp)).pos 0
  rw [neg_zero] at r
  have zz : (z p 0) 1 = -((z p 0) 1) := congrFun r 3
  rw [(h.view hp _).2]
  change (0 + L * (z p 0 1)) / _ = _
  rw [show (z p 0) 1 = 0 by karith [zz]]
  simp

lemma scale_ok (hp : (b).Wide p) (s) : 0.574 ≤ sc p s ∧ sc p s ≤ 0.581 :=
  h.geo.scaleR_bounds (h.z_small hp s)

lemma radial_ok : 0.333 ≤ iv ∧ iv ≤ 0.334 := by
  obtain ⟨l, u⟩ := abs_le.mp h.geo.rad_near
  change _ ≤ e.mag.rad - 3 at l
  change e.mag.rad - 3 ≤ _ at u
  have p : 0 < e.mag.rad := by karith [l]
  rw [← one_div, le_div_iff₀ p, div_le_iff₀ p]
  constructor <;> karith [l, u]

variable [ArcTheory]

private lemma keel_hol {g d : K → K} {x}
    (hp : (b).Wide (g x)) (hg : HolAt g x) (hd : HolAt d x) :
    HolAt (fun y => z (g y) (d y)) x := by
  have hz : HolAt (fun y => vec3 (g y) 0 (d y)) x := by
    refine holAt_pi_iff.mpr ?_
    intro i; fin_cases i
    · exact hg
    · exact HolAt.const 0
    · exact hd
  have hr (f) : HolAt (e.roll.val f) (vec3 (g x) 0 (d x)) :=
    ⟨_, (h.follows.reg f).hol _ (h.room_wide hp)⟩
  rw [holAt_pi_iff]
  intro i; fin_cases i
  · exact (hr (.pos 2)).comp (f := fun y => vec3 (g y) 0 (d y)) hz
  · exact (hr (.pos 3)).comp (f := fun y => vec3 (g y) 0 (d y)) hz

lemma view_s (hp : (b).Wide p) (s) :
    difZ ((b).radius p) s 1 = L * (sc p s * e.roll.zs p s 0) ∧
    difZ ((b).lat p) s 1 = L * (iv * e.roll.zs p s 1) := by
  have hz : HolAt (z p) s := h.keel_hol hp (.const _) .id
  obtain ⟨d₁, d₂⟩ := polar_comp h.geo (h.z_small hp s) (hz.hasDifZ 1)
  exact ⟨(d₁.congr (.of_forall fun t => (h.view hp t).1.symm)).difZ,
    (d₂.congr (.of_forall fun t => (h.view hp t).2.symm)).difZ⟩

lemma view_p (hp : (b).Wide p) (s) :
    difZ ((b).radius · s) p 1 = L * (sc p s * e.roll.zp p s 0) ∧
    difZ ((b).lat · s) p 1 = L * (iv * e.roll.zp p s 1) := by
  have hz : HolAt (fun x => z x s) p := h.keel_hol hp .id (.const _)
  obtain ⟨d₁, d₂⟩ := polar_comp h.geo («z» := fun x => z x s) (h.z_small hp s) (hz.hasDifZ 1)
  have wide : ∀ᶠ x in nhdsZ p, (b).Wide x := abs_near (LimZ.id.sub (.const _)) hp
  exact ⟨(d₁.congr (wide.mono fun _ hx => (h.view hx s).1.symm)).difZ,
    (d₂.congr (wide.mono fun _ hx => (h.view hx s).2.symm)).difZ⟩

lemma speed_s (hp : (b).Near p) (hs : |s| ≤ 0.2) :
    |difZ ((b).lat p) s 1 / L - 1/3| ≤ 1/100 ∧
    |difZ ((b).radius p) s 1| ≤ L / 4 := by
  have hw := h.wide_of_near hp
  obtain ⟨ds, ds'⟩ := h.view_s hw s
  have q : size (e.roll.zs p s - tangent s) ≤ 1/10^7 := h.follows.posT s (h.room_wide hw)
  obtain ⟨l, u⟩ := h.radial_ok
  have lv : 0 ≤ iv := by karith [l]
  rw [ds, ds', mul_div_cancel_left₀ _ h.len.pos.ne', abs_mul, abs_of_pos h.len.pos]
  constructor
  · have q' : |e.roll.zs p s 1 - s.cos| ≤ _ := (entry _ 1).trans q
    have lo : 0.979 ≤ e.roll.zs p s 1 := by karith [(abs_le.mp q').1, (near_cos hs).1]
    have hi : e.roll.zs p s 1 ≤ 1.001 := by karith [(abs_le.mp q').2, (near_cos hs).2]
    rw [abs_le]
    exact ⟨by karith [mul_le_mul l lo (by karith) lv],
      by karith [mul_le_mul u hi (by karith [lo]) (by karith)]⟩
  · have q' : |e.roll.zs p s 0 - -s.sin| ≤ _ := (entry _ 0).trans q
    have c : |e.roll.zs p s 0| ≤ 0.201 :=
      abs_le.mpr ⟨by karith [(abs_le.mp q').1, (near_sin hs).2],
        by karith [(abs_le.mp q').2, (near_sin hs).1]⟩
    obtain ⟨sl, su⟩ := h.scale_ok hw s
    rw [abs_mul, abs_of_pos (by karith [sl]), div_eq_mul_one_div L]
    apply mul_le_mul_of_nonneg_left _ h.len.pos.le
    exact (mul_le_mul su c (abs_nonneg _) (by karith)).trans (by karith)

lemma speed_p (hm : P.Main) (hp : (b).Near p) (hs : |s| ≤ 0.2) :
    L / 2 ≤ difZ ((b).radius · s) p 1 ∧
    |difZ ((b).lat · s) p 1| ≤ L / 4 := by
  have hw := h.wide_of_near hp
  obtain ⟨ds, ds'⟩ := h.view_p hw s
  have q := h.follows.posP s (h.room_wide hw)
  rw [h.orient, ite_eq_left hm, neg_one_smul, ← sub_eq_add_neg] at q
  rw [ds, ds', abs_mul, abs_of_pos h.len.pos]
  constructor
  · have q' : |e.roll.zp p s 0 - s.cos| ≤ _ := (entry _ 0).trans q
    have lo : 0.979 ≤ e.roll.zp p s 0 := by karith [(abs_le.mp q').1, (near_cos hs).1]
    obtain ⟨sl, _⟩ := h.scale_ok hw s
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ h.len.pos.le
    karith [mul_le_mul sl lo (by karith) (by karith [sl])]
  · have q' : |e.roll.zp p s 1 - s.sin| ≤ _ := (entry _ 1).trans q
    have c : |e.roll.zp p s 1| ≤ 0.201 :=
      abs_le.mpr ⟨by karith [(abs_le.mp q').1, (near_sin hs).1],
        by karith [(abs_le.mp q').2, (near_sin hs).2]⟩
    obtain ⟨l, u⟩ := h.radial_ok
    rw [abs_mul, abs_of_pos (by karith [l]), div_eq_mul_one_div L]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul u c (abs_nonneg _) (by karith)).trans (by karith)) h.len.pos.le

lemma bow [IntegrationTheory] (hm : P.Main) : (b).Bow e.mag.h where
  equator hp := h.equator (h.wide_of_near hp)
  slope {p s} hp hl hu := by
    have hw := h.wide_of_near hp
    obtain ⟨l, u⟩ := h.scale_ok hw s
    rw [(h.view_s hw s).1]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (h.thrust.bow hm (le_of_lt hp) s hl hu)
          (by karith [l])).trans
        (mul_le_of_le_one_left (h.mag.pos _).le (by karith [u]))) h.len.pos.le
  up hp hs := (h.speed_s hp hs).1
  away {p s} hp hl hu := by
    have hw := h.wide_of_near hp
    rw [(h.view hw _).1, (h.view hw _).1]
    apply radius_gap h.geo (h.z_small hw _) (h.z_small hw _)
    have q (t) : |z p t 0 - t.cos| ≤ 1/10^7 :=
      (entry _ 0).trans (h.follows.pos t (h.room_wide hw))
    karith [(abs_le.mp (q s)).2, away_cos hl hu, (abs_le.mp (q 0)).1, K.cos_zero]
  right hp hs := (h.speed_p hm hp hs).1
  lat_p hp hs := (h.speed_p hm hp hs).2
  radial_speed hp hs := (h.speed_s hp hs).2

end Driven
end

/-!
# Directional location

The spatial covector of interest, `Spine.testCov`, has radial
component tiny even on the scale of the scanner tests,
and inclination near one.

-/

section

namespace Compass
open Hall

section
variable [Zoom] (z y : K) (ξ : KV 3)

/-- Component along the negative unit longitude direction. -/
def along := z.sin * ξ 0 - z.cos * ξ 1
def side := z.cos * ξ 0 + z.sin * ξ 1

def out := y.cos * side z ξ + y.sin * ξ 2
def lat := -y.sin * side z ξ + y.cos * ξ 2

lemma length_nonneg : 0 ≤ length ξ := K.sqrt_nonneg _

lemma lengths : length ξ ^ 2 = along z ξ ^ 2 + out z y ξ ^ 2 + lat z y ξ ^ 2 := by
  have t : out z y ξ ^ 2 + lat z y ξ ^ 2 = side z ξ ^ 2 + ξ 2 ^ 2 := by
    unfold out lat
    karith [congrArg (· * (side z ξ ^ 2 + ξ 2 ^ 2)) (K.sin_sq_add_cos_sq y)]
  rw [add_assoc, t]
  change K.sqrt _ ^ 2 = _
  rw [K.sq_sqrt (show 0 ≤ ξ ⬝ᵥ ξ from Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)),
    dotProduct, Fin.sum_univ_three]
  unfold along side
  karith [congrArg (· * (ξ 0 ^ 2 + ξ 1 ^ 2)) (K.sin_sq_add_cos_sq z)]

variable (q : X)

lemma p_phi : pPhi (AxK.polar q) ξ = -(q 2 * (q 3).cos * along (q 1) ξ) := by
  change q 2 * ((q 3).cos * (q 1).cos) * ξ 1 - q 2 * ((q 3).cos * (q 1).sin) * ξ 0 = _
  unfold along; karith

lemma radial_dot : spatialPart (AxK.polar q) ⬝ᵥ ξ = q 2 * out (q 1) (q 3) ξ := by
  rw [dotProduct, Fin.sum_univ_three]
  change q 2 * ((q 3).cos * (q 1).cos) * ξ 0 +
    q 2 * ((q 3).cos * (q 1).sin) * ξ 1 + q 2 * (q 3).sin * ξ 2 = _
  unfold out side; karith

lemma polar (p : X) :
    let r := q 2
    let z := q 1
    let y := q 3
    let ξ := spatialPart p
    let v := (AxK.polarJac q)ᵀ *ᵥ p
    v 1 = -(r * y.cos * along z ξ) ∧
    v 2 = out z y ξ ∧ v 3 = r * lat z y ξ := by
  intro r z y _ξ v
  dsimp only [v]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  change
    0*p 0 + (-r*y.cos*z.sin) * p 1 + (r*y.cos*z.cos) * p 2 + 0*p 3 =
      -(r*y.cos*(z.sin*p 1-z.cos*p 2)) ∧
    0*p 0 + y.cos*z.cos*p 1 + y.cos*z.sin*p 2 + y.sin*p 3 =
      y.cos*(z.cos*p 1+z.sin*p 2) + y.sin*p 3 ∧
    0*p 0 + (-r*y.sin*z.cos)*p 1 + (-r*y.sin*z.sin)*p 2 + r*y.cos*p 3 =
      r*(-y.sin*(z.cos*p 1+z.sin*p 2) + y.cos*p 3)
  exact ⟨by karith, by karith, by karith⟩

lemma tri {Q : KMat 4 4} {b c d : K}
    (h : (Q 0 1 = 0 ∧ Q 1 1 = b ∧ Q 2 1 = 0 ∧ Q 3 1 = 0) ∧
      (Q 0 2 = 0 ∧ Q 1 2 = 0 ∧ Q 2 2 = c ∧ Q 3 2 = 0) ∧
      (Q 0 3 = 0 ∧ Q 1 3 = 0 ∧ Q 2 3 = 0 ∧ Q 3 3 = d))
    (p : X) :
    (Qᵀ *ᵥ p) 1 = b * p 1 ∧ (Qᵀ *ᵥ p) 2 = c * p 2 ∧ (Qᵀ *ᵥ p) 3 = d * p 3 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h]

variable [Request] [Design] [Block] [Ridge] [Loop] (a : Belt) (b : Boost K)

lemma components (t z : K) (x : Z) (p : X) :
    let r := a.toPolar x 0
    let y := a.toPolar x 1
    let ξ := spatialPart p
    let v := (a.frame t z x * b.basis a)ᵀ *ᵥ p
    v 1 = -(b.vz/a.len * r * y.cos * along z ξ) ∧
    v 2 = a.mag.scaleR (a.x x 0) * out z y ξ ∧
    v 3 = a.mag.rad⁻¹ * (r * lat z y ξ) := by
  intro r y ξ
  dsimp only
  rw [Belt.frame, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h₁ := tri (Q := b.basis a) (b := 3*b.vz/a.len) (c := 1) (d := 1)
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  have h₂ := tri (Q := diag2 (Matrix.diagonal (vec2 (K.real (√3)) (1/3)))
      (a.mag.merJac (a.x x))) (b := 1/3) (c := a.mag.scaleR (a.x x 0)) (d := a.mag.rad⁻¹)
    ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨hz, hx, hy⟩ := polar (a.polar t z x) p
  rw [(h₁ _).1, (h₁ _).2.1, (h₁ _).2.2, (h₂ _).1, (h₂ _).2.1, (h₂ _).2.2,
    hz, hx, hy, one_mul, one_mul]
  refine ⟨?_, rfl, rfl⟩
  change _ * (_ * -(r * y.cos * along z ξ)) = _
  karith

end

section
variable [Zoom] {s ε : K}

lemma beam (hs : 0 < s) (sm : s ≤ 0.01) (he : 0 < ε)
    (q : X) (hr : radius (AxK.polar q) = q 2) (pr : 0 < q 2) (hy : 1-(q 3).cos ≤ ε/2)
    (ξ : KV 3)
    (h : let z := q 1; let y := q 3; let a := along z ξ
         0 < a ∧ |out z y ξ| ≤ s*ε*a ∧ |lat z y ξ| ≤ s*ε*a) :
    ξ ≠ 0 ∧ |radial (AxK.polar q) ξ| / s ≤ ε ∧
      |inclination (AxK.polar q) ξ - 1| ≤ ε := by
  let a := along (q 1) ξ
  let b := out (q 1) (q 3) ξ
  let c := lat (q 1) (q 3) ξ
  change 0 < a ∧ |b| ≤ s*ε*a ∧ |c| ≤ s*ε*a at h
  obtain ⟨ha, hb, hc⟩ := h
  have eq : length ξ ^ 2 = a^2 + b^2 + c^2 := lengths _ _ ξ
  have lo : a ≤ length ξ :=
    (sq_le_sq₀ ha.le (length_nonneg ξ)).mp (by karith [eq, sq_nonneg b, sq_nonneg c])
  have pl := ha.trans_le lo
  have w := mul_pos hs he
  have hi : length ξ ≤ a + s*ε*a + s*ε*a := by
    have bm := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have cm := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at bm cm
    apply (sq_le_sq₀ pl.le (by positivity)).mp
    karith [eq, bm, cm, mul_pos w (pow_pos ha 2), sq_nonneg (s*ε*a)]
  refine ⟨?_, ?_, ?_⟩
  · intro nz
    simp [a, along, nz] at ha
  · rw [radial, radial_dot, hr, mul_div_mul_left _ _ pr.ne', abs_div, abs_of_pos pl,
      div_le_iff₀ hs, div_le_iff₀ pl]
    exact hb.trans (by karith [mul_le_mul_of_nonneg_left lo w.le])
  · rw [inclination, p_phi, hr, neg_neg, mul_assoc, mul_div_mul_left _ _ pr.ne']
    change |(q 3).cos * a / length ξ - 1| ≤ ε
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ?_)]
    · rw [sub_le_comm, le_div_iff₀ pl]
      karith [hi, mul_le_mul_of_nonneg_right hy ha.le,
        mul_le_mul_of_nonneg_right sm (mul_pos he ha).le, mul_le_mul_of_nonneg_left lo he.le,
        mul_pos he ha]
    · exact (div_le_one pl).mpr
        ((mul_le_of_le_one_left ha.le (le_trans (le_abs_self _) (K.abs_cos_le_one _))).trans lo)

lemma cone {a : Hall K} {x : X} {ξ : KV 3} (hx : 2 ≤ radius x)
    (hx' : |a.R x - 1/200| ≤ 0.0001)
    (hl : length ξ = 1) (h : a.Cone 0.001 x ξ) : 1/1000 ≤ |pPhi x ξ| := by
  have k : 0.002 ≤ |inclination x ξ| := by
    rcases min_le_iff.mp (max_le_iff.mp h.2).2 with e|e
    · karith [(abs_le.mp hx').1, (abs_le.mp e).2, le_abs_self (inclination x ξ)]
    · karith [(max_le_iff.mp e).2]
  have px : 0 < radius x := by karith [hx]
  rw [inclination, hl, mul_one, abs_div, abs_of_pos px, le_div_iff₀ px, abs_neg] at k
  karith [k, hx]

end
end Compass

/-! ## Belt location and the glider momenta -/

open Hall Compass
open Deckhouse (entry)

variable [Request] [Design] [Block] [Ridge] [Loop] [Board.Theory]
variable [Wing.Theory] [Belt.Geometry]

variable [Zoom] {P : Pattern} {H t : ℝ} {k : Mode} {e : Engine} {m : Mark K}
local notation "a" => e.belt P
local notation "A" => e.form P k m
local notation "b" => Ann.toSpine A
local notation "M₀" => K.real P.M
local notation "H₀" => K.real H
local notation "Ω" => K.real (bill P H)

lemma Check.value [GenericTheory] (h : Check P H t e k) (f) {x} (hx : x ∈ P.u.strip) :
    |e.roll.val f x| ≤ M₀ := by
  have l := h.fuel.low f x (h.more hx) 0 (by decide) 0 (fun i => Fin.elim0 i)
  rw [iterZ_zero, Cart.size_k] at l
  exact l

namespace Started
local notation "L" => Belt.len a
local notation "δ" => minor e.mag

variable (h : Started P H t e k m)
include h

lemma small : δ ≤ 0.0001 :=
  ((h.toCheck.band _).lt (h.num 0.0001) (by price [])).le

lemma location {x} (hx : x ∈ (b).tube) :
    2 ≤ radius x ∧ ∀ c : Hall K, c.s = e.mag.s → |c.R x - 1/200| ≤ δ := by
  obtain ⟨q, hq, rfl⟩ := h.home.charted.onto hx
  let z := e.roll.z (q 2) 0 (q 3)
  have sz : size z ≤ 20 := (h.geo.box_small
    (h.follows.box _ (h.room_wide hq))).le.trans (by karith)
  rw [h.home.chart (h.range hq)]
  have near := (h.geo.send_near (q 0) (q 1) sz).1
  change |radius _ - _| ≤ _ at near
  refine ⟨by karith [(abs_le.mp near).1], ?_⟩
  intro c hc
  rw [R, hc, show radius ((a).send _ _ z) = _ from h.geo.srad_send _ _ sz]
  have gap : |(a).toPolar z 0 - e.mag.rad| ≤ e.mag.D * Ω :=
    ((entry _ 0).trans (h.geo.toPolar_bound sz)).trans
      (mul_le_mul_of_nonneg_left (h.below (by simp [billList])).le (h.mag.pos _).le)
  have ps := h.mag.pos sVal
  rw [div_sub' ps.ne', abs_div, abs_of_pos ps, div_le_iff₀ ps]
  have eq : 3 + e.mag.s * (1/200) = e.mag.rad := by
    rw [Magnitude.rad, ridgeR, map_div₀, map_one, map_ofNat]
  rw [← eq, ← sub_sub] at gap
  exact gap.trans (((h.toCheck.band _).mul h.huge).lt
    ((h.toCheck.band _).mul (h.toCheck.band _)) (by price [])).le

private lemma latitude {z} (hz : size z ≤ 20) : 1-((a).toPolar z 1).cos ≤ δ/2 := by
  have pos : 1 ≤ e.mag.rad := by
    karith [(abs_le.mp (show |e.mag.rad-3| ≤ _ from h.geo.rad_near)).1]
  have bnd : |(a).toPolar z 1| ≤ L*20 := by
    change |(0+L * z 1)/e.mag.rad| ≤ _
    rw [zero_add, abs_div, abs_mul, abs_of_pos h.len.pos]
    apply (div_le_self (mul_nonneg h.len.pos.le (abs_nonneg _))
      (pos.trans (le_abs_self _))).trans
    exact mul_le_mul_of_nonneg_left ((entry z _).trans hz) h.len.pos.le
  have k := K.abs_cos_sub_cos_le 0 ((a).toPolar z 1)
  rw [K.cos_zero, zero_sub, abs_neg] at k
  refine ((le_abs_self _).trans k).trans (bnd.trans ?_)
  rw [div_eq_mul_one_div]
  exact ((h.len.mul (h.num 20)).lt ((h.toCheck.band _).mul (h.num (1/2))) (by price [])).le

private lemma priority {u r cy ell : K} (hr : |r - 3| ≤ 0.000001)
    (hc : 1/2 ≤ cy) (hc' : cy ≤ 1) (hell : |ell-1| ≤ 0.01)
    (ha : -(e.boost.vz/L * r * cy * u) = -(L*ell)) :
    0 < u ∧ 2*(L*Ω) ≤ e.mag.s * δ * u := by
  have lr := h.num r (by
    obtain ⟨l, u⟩ := abs_le.mp hr; constructor <;> karith [l, u])
  have lc := h.num cy (by constructor <;> karith [hc, hc'])
  have el := h.num ell (by
    obtain ⟨l, u⟩ := abs_le.mp hell; constructor <;> karith [l, u])
  have den := (((h.vz.mul h.len.inv).mul lr).mul lc)
  rw [div_eq_mul_inv, neg_inj] at ha
  have num := (h.len.mul el).mul den.inv
  rw [← ha, mul_right_comm, mul_inv_cancel₀ den.pos.ne', one_mul] at num
  exact ⟨num.pos,
    (((h.num 2).mul (h.len.mul h.huge)).lt
      (((h.toCheck.band _).mul (h.toCheck.band _)).mul num) (by price [])).le⟩

private lemma minor_component {v k m' : K} (hk : 0.5 ≤ k)
    (he : k * v = -(L*m')) (hm : |m'| ≤ M₀) :
    |v| ≤ 2*(L*Ω) := by
  have q := congrArg abs he
  rw [abs_mul, abs_of_pos (by karith [hk]), abs_neg, abs_mul, abs_of_pos h.len.pos] at q
  karith [q, mul_le_mul_of_nonneg_right hk (abs_nonneg v),
    mul_le_mul_of_nonneg_left (hm.trans h.m_le) h.len.pos.le]

variable [GenericTheory]

private lemma test (runs : e.Runs P t k m) {q} (hq : q ∈ (b).band) :
    (b).testCov q ≠ 0 ∧
      |radial ((b).chart q) ((b).testCov q)| / e.mag.s ≤ δ ∧
      |inclination ((b).chart q) ((b).testCov q) - 1| ≤ δ := by
  let z := e.roll.z (q 2) 0 (q 3)
  let r := (a).toPolar z 0
  let y := (a).toPolar z 1
  let mom := e.roll.mom (q 2) (q 3)
  let v := -((b).gCart ((b).chart q) *ᵥ (jac (b).chart q *ᵥ (b).vel q))
  let ξ := spatialPart v
  have hrm := h.room_wide hq
  have sz : size z ≤ 20 :=
    (h.geo.box_small (h.follows.box _ hrm)).le.trans (by karith)
  rw [h.home.chart (h.range hq)]
  have hr : |r-3| ≤ 0.000001 :=
    (entry _ 0).trans (h.geo.toPolar_near sz)
  have hy : 1-y.cos ≤ δ/2 := h.latitude sz
  apply beam (h.mag.pos _) ((h.toCheck.band _).lt (h.num _) (by price [])).le
    (h.mag.pos _) ((a).polar (q 0) (q 1) z)
    (h.geo.srad_send _ _ sz)
    (show 0 < r by karith [(abs_le.mp hr).1]) hy ξ

  have p : ((a).frame (q 0) (q 1) z * e.boost.basis (a))ᵀ *ᵥ v = -(L • mom) :=
    (Matrix.mulVec_neg _ _).trans (congrArg Neg.neg (runs.results.momentum hq))
  have c := components a e.boost (q 0) (q 1) z v
  dsimp only at c
  rw [p] at c

  have hm : |mom 1 - 1| ≤ 0.01 := by
    have e' : mom 1 = e.roll.ℓ (q 2) * 1 :=
      congrFun ((h.fuel.orbit hrm).momenta (q 3)) 1
    rw [e', mul_one]; exact h.spark.ell ⟨hrm.1.le, hrm.2.le⟩
  have rank := h.priority (u := along (q 1) ξ) hr (by karith [hy, h.small])
    (abs_le.mp (K.abs_cos_le_one y)).2 hm c.1.symm
  have bound (i) : |mom i| ≤ M₀ := h.value (.mom i) hrm
  refine ⟨rank.1, le_trans ?_ rank.2, le_trans ?_ rank.2⟩
  · exact h.minor_component (le_trans (by karith) (h.geo.scaleR_bounds sz).1)
      c.2.1.symm (bound 2)
  · have c' : 0.5 ≤ e.mag.rad⁻¹ * r := by
      obtain ⟨l, u⟩ := abs_le.mp h.geo.rad_near
      change _ ≤ e.mag.rad - 3 at l
      change e.mag.rad - 3 ≤ _ at u
      rw [← div_eq_inv_mul, le_div_iff₀ (by karith [l])]
      karith [u, (abs_le.mp hr).1]
    exact h.minor_component c' (by rw [mul_assoc]; exact c.2.2.symm) (bound 3)

lemma signal (runs : e.Runs P t k m) : (b).Signal e.mag where
  small := h.small
  radius hx := (h.location hx).2
  nonzero hq := (h.test runs hq).1
  radial hq := (h.test runs hq).2.1
  inclination hq := (h.test runs hq).2.2
  scanner he hx := cone (h.location hx).1 (((h.location hx).2 _ he).trans h.small)

end Started
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Motor
