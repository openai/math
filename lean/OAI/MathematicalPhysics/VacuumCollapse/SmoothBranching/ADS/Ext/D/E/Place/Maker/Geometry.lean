module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker.Offers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker.Ghost

/-!
# The grazing geometry of a layout

Local construction of the geometric clearance guarantees.
Use heights in units of δ². Write T for the (infinite but price 0)
stretch and L for √T.

We place sticks — lines in the (X,s)-plane for the Penrose patch.
On each, the height is quadratic with negative leading coefficient.
The stick is "pinned" very near the top, at its node center.

We choose slopes in boxes of widths comparable to e = 1/√L and
likewise the tops in boxes of that width around exact pinning.
(Here and below the constants can be standard but large.)
Use finite lists of forbidden coincidences involving older sticks;
these are the slope comparisons, specified-altitude hits and pair
crossings. By linear tests we avoid them at the natural scale e.
This file makes the list, analyzes pins and hits, and constructs
the boxes, including lifts. We then prove geometric clearance
across the whole campaign and complete `Maker`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KGrow
open ZoomCalc T.Glide G.Head

variable [Zoom]

open Atlas

/-! ## Elementary bounds -/

section
variable {x y z : K} {w : ℝ}

lemma priced (hx : Price w x) (g : y ≲ₖ x) : Price w y :=
  price_iff_kbound.mpr (g.up.trans (price_iff_kbound.mp hx))

lemma low_from (hx : Low w x) (g : x ≲ₖ y) : Low w y :=
  low_iff_kbound.mpr ((low_iff_kbound.mp hx).trans g.up)

lemma smaller (hx : High w x) (hy : Low w y) : x ≺ₖ y :=
  ((high_iff_kstrict.mp hx).trans_bound (low_iff_kbound.mp hy)).down

lemma div_bound (hx : x ≲ₖ y) (hz : z ≐ₖ 1) : x/z ≲ₖ y := by
  have h := hz.inv
  rw [inv_one] at h
  rw [div_eq_mul_inv]
  exact hx.mul_right h.1

lemma div_same (hx : x ≐ₖ y) (hz : z ≐ₖ 1) : x/z ≐ₖ y := by
  simpa only [div_eq_mul_inv, inv_one, mul_one] using hx.mul hz.inv

lemma mul_one_bound (hx : x ≐ₖ 1) (hy : y ≐ₖ 1) : x*y ≐ₖ 1 := by
  simpa only [mul_one] using hx.mul hy

lemma neg_sub_same (x y : K) : x-y ≐ₖ y-x := by
  simpa using ksame_neg (b := Ultra.Budget.base) (y-x)

lemma same_two : (2 : K) ≐ₖ 1 := by
  simpa only [map_ofNat] using
    (KSame.real (b := Ultra.Budget.base) (show (2:ℝ) ≠ 0 by norm_num))

lemma same_four : (4:K) ≐ₖ 1 := by
  rw [show (4:K) = 2*2 by norm_num]
  exact mul_one_bound same_two same_two

lemma square_bound (h : x^2 ≲ₖ y^2) : x ≲ₖ y :=
  (pow_kbound_pow_iff (by decide : 2 ≠ 0)).mp h

lemma square_same (h : x^2 ≐ₖ y^2) : x ≐ₖ y :=
  ⟨square_bound h.1, square_bound h.2⟩

lemma sqrt_long (hx : 1 ≺ₖ x) (hp : 0 ≤ x) : 1 ≺ₖ K.sqrt x := by
  intro k
  exact hx (by simpa only [K.sq_sqrt hp, one_pow] using k.pow 2)

lemma mul_tiny (hx : x ≺ₖ 1) (hy : y ≲ₖ 1) : y*x ≺ₖ 1 := by
  rw [mul_comm]; simpa only [one_mul] using hx.mul_bound hy one_ne_zero

lemma times_sq (hx : 1 ≺ₖ x) : x ≺ₖ x^2 := by
  simpa only [one_mul, sq] using hx.mul_bound (.refl x) hx.nz

lemma inv_tiny (hx : 1 ≺ₖ x) : x⁻¹ ≺ₖ 1 := by
  simpa only [inv_one] using hx.inv_rev one_ne_zero

lemma abs_bound (hx : |x| ≤ y) : x ≲ₖ y :=
  .of_abs_le (hx.trans (le_abs_self _))

lemma cancel_price (hy : Low 0 y) (h : Price w (x*y)) : Price w x := by
  simpa only [sub_zero, mul_div_cancel_right₀ _ hy.ne_zero] using h.div hy

end

/-! ## Pinning and heights -/

structure Plane where
  T : K
  A : K
  B : K

namespace Plane

variable (p : Plane)

def L := K.sqrt p.T
def e := (K.sqrt p.L)⁻¹
def alt (q : Pin) := p.A * q.1 - p.B * q.2^2

def vertex (r : Stick) := p.A * r.2 / (2*p.B)
def tilt (r : Stick) := p.vertex r - r.1.2

def tangent (q : Pin) := 2*p.B * q.2 / p.A

def axis (h : K) : Pin := (h / p.A, 0)

/-- Horizontal miss (intercept). -/
def miss (r : Stick) (q : Pin) := q.1 - r.2 * q.2 - (r.1.1 - r.2 * r.1.2)

/-- Maximum altitude on a stick. -/
def top (r : Stick) := p.alt r.1 + p.B * p.tilt r^2

/-- Where a stick hits the specified altitude; accessed for
altitudes lower than its center's. -/
def radius (r : Stick) (D : K) := K.sqrt ((p.top r - D) / p.B)

def hit (r : Stick) (D : K) (arm : Bool) : Pin :=
  let s := if arm then p.vertex r + p.radius r D else p.vertex r - p.radius r D
  (r.1.1 + r.2 * (s - r.1.2), s)

structure Sound : Prop where
  pt : 0 < p.T
  long : 1 ≺ₖ p.T
  cost : ExactPrice 0 p.T
  pa : 0 < p.A
  pb : 0 < p.B
  a : p.A ≐ₖ 1
  b : p.B ≐ₖ 1

structure Sized (q : Pin) : Prop where
  s : q.2 ≲ₖ p.L
  x : q.1 ≲ₖ p.T

/-- Successful stick pinning. -/
structure Pinned (r : Stick) : Prop extends p.Sound, p.Sized r.1 where
  tangent : r.2 - p.tangent r.1 ≲ₖ p.e

namespace Sound

variable {p} (h : p.Sound)
include h

lemma sqL : p.L^2 = p.T := K.sq_sqrt h.pt.le

lemma pL : 0 < p.L := K.sqrt_pos.mpr h.pt
lemma len : 1 ≺ₖ p.L := sqrt_long h.long h.pt.le
lemma sqrt_len : 1 ≺ₖ K.sqrt p.L := sqrt_long h.len h.pL.le
lemma tiny : p.e ≺ₖ 1 := inv_tiny h.sqrt_len
lemma pos : 0 < p.e := inv_pos.mpr (K.sqrt_pos.mpr h.pL)
lemma short : p.L ≺ₖ p.T := h.sqL ▸ times_sq h.len

lemma wide : 1 ≺ₖ p.e * p.L := by
  have ns := K.sqrt_pos.mpr h.pL
  rw [e, show (K.sqrt p.L)⁻¹ * p.L = K.sqrt p.L from
    (inv_mul_eq_iff_eq_mul₀ ns.ne').mpr (by rw [← sq, K.sq_sqrt h.pL.le])]
  exact h.sqrt_len

lemma narrow : p.T⁻¹ ≺ₖ p.e :=
  ((by simpa only [K.sq_sqrt h.pL.le] using times_sq h.sqrt_len :
    K.sqrt p.L ≺ₖ p.L).trans h.short).inv_rev h.sqrt_len.nz

lemma cL : ExactPrice 0 p.L := by simpa only [zero_div, L] using h.cost.sqrt h.pt.le
lemma ce : ExactPrice 0 p.e := by simpa only [zero_div, neg_zero, e] using (h.cL.sqrt h.pL.le).inv

lemma axis (d) : p.alt (p.axis d) = d := by
  simp [Plane.axis, alt, mul_div_cancel₀ _ h.pa.ne']

lemma axis_sized {d} (hd : d ≲ₖ p.T) : p.Sized (p.axis d) :=
  ⟨.zero, div_bound hd h.a⟩

lemma tangent {q} (hq : p.Sized q) : p.tangent q ≲ₖ p.L :=
  div_bound ((mul_one_bound same_two h.b).1.mul_left hq.s) h.a

lemma square {x} (hx : x ≲ₖ p.L) : x^2 ≲ₖ p.T :=
  h.sqL ▸ hx.pow _

lemma product {x y} (hx : x ≲ₖ p.L) (hy : y ≲ₖ p.L) : x*y ≲ₖ p.T :=
  h.sqL ▸ (sq p.L) ▸ hx.mul hy

lemma alt {q} (hq : p.Sized q) : p.alt q ≲ₖ p.T :=
  (h.a.1.mul_left hq.x).sub (h.b.1.mul_left (h.square hq.s))

lemma profile (r q) :
    p.alt q = p.top r + p.A * miss r q - p.B * (q.2 - p.vertex r)^2 := by
  have eq : 2*p.B * p.vertex r = p.A * r.2 :=
    mul_div_cancel₀ _ (mul_pos (by norm_num) h.pb).ne'
  unfold top tilt miss Plane.alt
  linear_combination (r.1.2 - q.2) * eq

end Sound

namespace Pinned
variable {p} {r : Stick} (h : p.Pinned r)
include h

lemma slope : r.2 ≲ₖ p.L := by
  have add := (h.tangent.trans (h.tiny.trans h.len).bound).add (h.toSound.tangent h.toSized)
  rwa [sub_add_cancel] at add

lemma vertex : p.vertex r ≲ₖ p.L :=
  div_bound (h.a.1.mul_left h.slope) (mul_one_bound same_two h.b)

lemma tilt : p.tilt r ≺ₖ 1 := by
  have eq : p.tilt r = p.A * (r.2 - p.tangent r.1)/(2*p.B) := by
    unfold Plane.tilt Plane.vertex Plane.tangent
    rw [mul_sub, mul_div_cancel₀ _ h.pa.ne', sub_div, mul_div_cancel_left₀]
    exact mul_ne_zero (by norm_num) h.pb.ne'
  rw [eq]
  exact (div_bound (h.a.1.mul_left h.tangent) (mul_one_bound same_two h.b)).trans_strict h.tiny

lemma slope_price : Price 0 r.2 := priced h.cL.price h.slope

lemma rise : p.top r - p.alt r.1 ≺ₖ 1 := by
  rw [top, add_sub_cancel_left, sq]
  exact mul_tiny (mul_tiny h.tilt h.tilt.bound) h.b.1

lemma peak : p.top r ≲ₖ p.T := by
  have aux := (h.rise.trans h.long).bound.add (h.alt h.toSized)
  rwa [sub_add_cancel] at aux

/-- The potential excess above pinning altitude is tiny. -/
lemma excess {q} (m : miss r q ≺ₖ 1) :
    max (p.alt q - p.alt r.1) 0 ≺ₖ 1 := by
  rcases le_total (p.alt q - p.alt r.1) 0 with le|le
  · rw [max_eq_right le]
    exact KLittle.zero.strict one_ne_zero
  rw [max_eq_left le]
  apply KBound.trans_strict (KBound.of_le le _) (h.rise.add (mul_tiny m h.a.1))
  rw [h.profile r]
  have nn := mul_nonneg h.pb.le (sq_nonneg (q.2 - p.vertex r))
  linarith only [nn]

lemma size {q} (m : miss r q ≲ₖ 1) (l : -1 ≤ p.alt q) : p.Sized q := by
  have bounds := (h.peak.add ((h.a.1.mul_left m).trans h.long.bound)).add h.long.bound
  have bq : p.B * (q.2 - p.vertex r)^2 ≲ₖ p.T := by
    apply (KBound.of_le (mul_nonneg h.pb.le (sq_nonneg _)) _).trans bounds
    rw [h.profile r] at l
    linarith only [l]
  have d := div_bound bq h.b
  rw [mul_div_cancel_left₀ _ h.pb.ne', ← h.sqL] at d
  have s := (square_bound d).add h.vertex
  rw [sub_add_cancel] at s
  refine ⟨s, ?_⟩
  have eq : q.1 = r.1.1 + r.2 * (q.2 - r.1.2) + miss r q := by unfold miss; ring
  rw [eq]
  exact (h.x.add (h.product h.slope (s.sub h.s))).add (m.trans h.long.bound)

end Pinned

/-- A level well below this pin. -/
structure Reaches (r : Stick) (D : K) : Prop extends p.Pinned r where
  nn : 0 ≤ D
  lt : D < p.alt r.1
  drop : p.alt r.1 - D ≐ₖ p.T

lemma hit_miss (r D arm) : miss r (p.hit r D arm) = 0 := by
  dsimp only [hit, miss]; ring

namespace Reaches

variable {p} {r : Stick} {D : K} (h : p.Reaches r D)
include h

lemma height : p.top r - D ≐ₖ p.T := by
  have aux := ((h.rise.trans h.long).trans_bound h.drop.2).add_same.trans h.drop
  rwa [show p.alt r.1 - D + (p.top r - p.alt r.1) = p.top r - D by ring] at aux

lemma radius_sq : p.radius r D ^ 2 = (p.top r - D) / p.B :=
  K.sq_sqrt (div_nonneg (sub_nonneg.mpr (h.lt.le.trans (le_add_of_nonneg_right
    (mul_nonneg h.pb.le (sq_nonneg _))))) h.pb.le)

lemma radius : p.radius r D ≐ₖ p.L := by
  apply square_same
  rw [h.radius_sq, h.sqL]
  exact div_same h.height h.b

lemma hit_alt (arm) : p.alt (p.hit r D arm) = D := by
  have eq : ((p.hit r D arm).2 - p.vertex r)^2 = p.radius r D^2 := by
    dsimp only [hit]; split <;> ring
  rw [h.profile r, hit_miss, mul_zero, add_zero, eq, h.radius_sq,
    mul_div_cancel₀ _ h.pb.ne', sub_sub_cancel]

lemma hit_sized (arm) : p.Sized (p.hit r D arm) :=
  h.size (by rw [hit_miss]; exact .zero) (by rw [h.hit_alt]; exact le_trans (by simp) h.nn)

lemma split : (p.hit r D true).2 - (p.hit r D false).2 ≐ₖ p.L := by
  change p.vertex r + _ - (p.vertex r - _) ≐ₖ _
  rw [show p.vertex r + p.radius r D - (p.vertex r - p.radius r D) = 2 * p.radius r D by ring]
  simpa only [one_mul] using same_two.mul h.radius

/-- Nearby passages have s-displacement controlled by the altitude error over L. -/
lemma approach (q) : ∃ arm, p.L * (q.2 - (p.hit r D arm).2) ≲ₖ
    p.A * miss r q - (p.alt q - D) := by
  have prod : p.B * ((q.2 - (p.hit r D true).2) * (q.2 - (p.hit r D false).2)) =
      p.A * miss r q - (p.alt q - D) := by
    have eq := congrArg (p.B * ·) h.radius_sq
    rw [mul_div_cancel₀ _ h.pb.ne'] at eq
    change p.B * ((q.2 - (_ + _)) * (q.2 - (_ - _))) = _
    rw [h.profile r]
    linear_combination -eq
  have bound : (q.2 - (p.hit r D true).2) * (q.2 - (p.hit r D false).2) ≲ₖ
      p.A * miss r q - (p.alt q - D) := by
    rw [← prod]
    conv_lhs => rw [← one_mul ((_ - _) * (_ - _))]
    exact h.b.2.mul .rfl
  have split := h.split.2
  rw [show (p.hit r D true).2 - (p.hit r D false).2 =
    (q.2 - (p.hit r D false).2) - (q.2 - (p.hit r D true).2) by ring] at split
  rcases kbound_total Ultra.Budget.base (q.2 - (p.hit r D true).2)
    (q.2 - (p.hit r D false).2) with le|le
  · rw [mul_comm] at bound
    exact ⟨true, ((split.trans (KBound.rfl.sub le)).mul .rfl).trans bound⟩
  · exact ⟨false, ((split.trans (le.sub .rfl)).mul .rfl).trans bound⟩

/-- A passage at specified height is far in s from its center. -/
lemma far (q) (missed : miss r q ≲ₖ 1) (error : p.alt q - D ≲ₖ 1) :
    q.2 - r.1.2 ≐ₖ p.L := by
  have k := ((h.a.1.mul_left missed).sub error).trans_strict h.long
  have rise := (k.trans_bound h.height.2).add_same.trans h.height
  have sq : (q.2 - p.vertex r)^2 ≐ₖ p.L^2 := by
    rw [h.sqL]
    have eq : p.B * (q.2 - p.vertex r)^2 =
        p.top r - D + (p.A * miss r q - (p.alt q - D)) := by
      rw [h.profile r]; ring
    rw [← eq] at rise
    have k := div_same rise h.b
    rwa [mul_div_cancel_left₀ _ h.pb.ne'] at k
  have d := square_same sq
  have w := ((h.tilt.trans h.len).trans_bound d.2).add_same.trans d
  rwa [tilt, sub_add_sub_cancel] at w

end Reaches

end Plane

variable [Request] [Design] [Forecast] {b : Book}

def chart (a : Atlas b) (c : a.Cell) : Plane :=
  ⟨a.stretch,
   (a.lamp.D/b.δ)^2 * (a.lensAt c).α,
   (a.lamp.D/b.δ)^2 * (a.lensAt c).κ⟩

def level (a : Atlas b) (d : K) := (Rung.steps b.page + 2 - d) * a.stretch

def start (a : Atlas b) (c : a.Cell) (n : Node b.page) :=
  level a (a.birth c n)

lemma depth_eq (a : Atlas b) (d) : a.depth d = level a d * b.δ^2 := by
  rw [a.depth_eq, level, mul_assoc]

/-- Stage properties used here. -/
structure Season (a : Atlas b) : Prop extends a.FieldOK, a.SheetOK where
  read : a.toSheet.Readable
  A : Lifts (fun c => (chart a c).A)
  B : Lifts (fun c => (chart a c).B)
  sound (c) : (chart a c).Sound

variable {a : Atlas b} {c : a.Cell}

omit [Request] [Design] [Forecast] in
private lemma near_unit {x : K} (lo : 1/4 ≤ x) (hi : x ≤ 2) : x ≐ₖ 1 := by kgrow [lo, hi]

lemma Stage.season [FrameTheory] {i} (h : Stage i a) : Season a := by
  refine ⟨h.toFieldOK, h.toSheetOK, h.read,
    .mul (.const _) (h.frame.entry _ _), .mul (.const _) h.κ, fun c => ?_⟩
  obtain ⟨al, au⟩ := abs_le.mp (show |(a.lensAt c).α - 1| ≤ _ from h.diag c 2)
  obtain ⟨bl, bu⟩ := abs_le.mp (h.lit c).κ_bound
  have r := h.tariff.δ_pos
  have pos := pow_pos (div_pos (r.trans_le h.δ_le) r) 2
  have d : a.lamp.D/b.δ ≐ₖ 1 := near_unit
    ((le_div_iff₀ r).mpr (by linarith only [r, h.δ_le]))
    ((div_le_iff₀ r).mpr (by linarith only [r, h.D_le]))
  have dsq : (a.lamp.D/b.δ)^2 ≐ₖ 1 := by rw [sq]; exact mul_one_bound d d
  exact ⟨h.pos, h.long, h.tariff.stretch,
    mul_pos pos (by linarith! only [al]),
    mul_pos pos (by linarith only [bl]),
    mul_one_bound dsq (near_unit (by linarith! only [al]) (by linarith only [au])),
    mul_one_bound dsq (near_unit (by linarith only [bl]) (by linarith only [bu]))⟩

lemma date_le (d : Date b.page) : (d.val : K) ≤ Rung.steps b.page :=
  Nat.cast_le.mpr (Nat.lt_succ_iff.mp d.isLt)

/-- Appointment range features. The late end of the final appointment
zone can approach height 0 on the stretched scale, but then there are
no later choke levels, nor multiple nodes. -/
structure Time (a : Atlas b) (c : a.Cell) (n : Node b.page) : Prop where
  lower : -1 ≤ a.birth c n
  end_or :
    a.birth c n ≤ n.date.val + 0.73 ∨
    (n.job.date.val = Rung.steps b.page ∧ 0.125 ≤ start a c n)

namespace Season
variable (h : Season a) {n : Node b.page} (act : a.works c n.job)
include h

lemma root_time {j} (act : a.works c j) : Time a c (.root j) := by
  have zone := h.on_day c
  rw [h.purpose act] at zone
  cases j with
  | cut t =>
    obtain ⟨l, u⟩ := abs_le.mp (show |a.rho c| ≤ 0.20 from zone)
    exact ⟨le_trans (by norm_num) l, .inl (u.trans (by
      exact (show (0.20:K) ≤ 0.73 by norm_num).trans (le_add_of_nonneg_left
        (Nat.cast_nonneg _))))⟩
  | star d _ =>
    have ⟨l, u⟩ := zone
    refine ⟨show -1 ≤ a.rho c from
      le_trans (by norm_num : (-1:K) ≤ -0.33)
        (l.trans (sub_le_self _ (Nat.cast_nonneg _))), ?_⟩
    split at u
    · rw [Maker.depth_eq] at u
      exact .inr ⟨by assumption, le_of_mul_le_mul_right u (pow_pos delta_pos _)⟩
    · exact .inl (sub_le_iff_le_add'.mp u)
  | loom d =>
    have e : a.rho c = d.val := zone.2
    exact ⟨le_trans (by norm_num) ((Nat.cast_nonneg _).trans e.ge),
      .inl (e.trans_le (le_add_of_nonneg_right (by norm_num)))⟩

include act in
lemma session : Time a c n := by
  cases n using Node.cases with
  | root _ => exact h.root_time act
  | kid _ _ d _ =>
    exact ⟨le_trans (by simp) (Nat.cast_nonneg d.val),
      .inl (show (d.val:K) ≤ d.val + 0.73 by norm_num)⟩

lemma high {x : K} (hx : x ≤ Rung.steps b.page + 1) :
    a.stretch ≤ level a x :=
  le_mul_of_one_le_left h.pos.le (by linarith only [hx])

lemma choke (d : Date b.page) : 0 ≤ level a d.val :=
  h.pos.le.trans (h.high ((date_le d).trans (by simp)))

include act

lemma tall_or :
    (a.birth c n ≤ n.date.val + 0.73 ∧ a.stretch ≤ start a c n) ∨
      (n.job.date.val = Rung.steps b.page ∧ 0.125 ≤ start a c n) :=
  (h.session act).end_or.imp_left fun l => ⟨l, h.high (l.trans
    (add_le_add (date_le _) (by norm_num)))⟩

lemma tall : 0.12 ≤ start a c n := by
  rcases h.tall_or act with H|H
  · have l := h.long.lt; rw [abs_one, abs_of_pos h.pos] at l
    exact (le_trans (by norm_num) l.le).trans H.2
  · exact le_trans (by norm_num) H.2

lemma start_nn : 0 ≤ start a c n := le_trans (by norm_num) (h.tall act)

lemma fits : start a c n ≲ₖ a.stretch := by
  have hi : start a c n ≤ (Rung.steps b.page + 3) * a.stretch :=
    mul_le_mul_of_nonneg_right (by linarith only [(h.session act).lower]) h.pos.le
  have bnd : (Rung.steps b.page + 3 : K) ≲ₖ 1 := by
    rw [kbound_one_iff]
    exact ⟨Rung.steps b.page + 3, by
      rw [abs_of_pos (by positivity), map_add, map_natCast, map_ofNat]⟩
  exact (KBound.of_le (h.start_nn act) hi).trans (bnd.mul_left .rfl)

lemma early (hne : n.job.date.val ≠ Rung.steps b.page) :
    a.birth c n ≤ n.date.val + 0.73 ∧ a.stretch ≤ start a c n :=
  (h.tall_or act).resolve_right (fun e => hne e.1)

/-- A later choke is always available and well below. -/
lemma dropped {d} (later : n.date < d) :
    level a d.val < start a c n ∧ start a c n - level a d.val ≐ₖ a.stretch := by
  have ne : n.job.date.val < Rung.steps b.page :=
    (Fin.lt_def.mp (n.birth.trans_lt later)).trans_le (Nat.lt_succ_iff.mp d.isLt)
  have t := (h.early act ne.ne).1
  have dl : (n.date.val : K)+1 ≤ d.val := by
    exact_mod_cast (Fin.lt_def.mp later : n.date.val + 1 ≤ d.val)
  have lo : a.stretch / 4 ≤ start a c n - level a d.val := by
    rw [start, level, level, ← sub_mul, sub_sub_sub_cancel_left]
    calc
      _ = 1/4 * a.stretch := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [dl,t]) h.pos.le
  have q := div_pos h.pos (by norm_num : (0:K)<4)
  have dp := q.trans_le lo
  refine ⟨sub_pos.mp dp, ?_⟩
  exact ⟨(KBound.of_le dp.le (sub_le_self _ (h.choke _))).trans (h.fits act),
    (div_same .rfl same_four).2.trans (KBound.of_le q.le lo)⟩

lemma reach {r} (pin : (chart a c).Pinned r)
    (alt : (chart a c).alt r.1 = start a c n)
    {d} (later : n.date < d) : (chart a c).Reaches r (level a d.val) := by
  have g := h.dropped act later
  rw [← alt] at g
  exact ⟨pin, h.choke _, g.1, g.2⟩

lemma reaches_end {r} (pin : (chart a c).Pinned r)
    (alt : (chart a c).alt r.1 = start a c n)
    (hne : n.job.date.val ≠ Rung.steps b.page) :
    (chart a c).Reaches r 0 := by
  have ht := (h.early act hne).2
  refine ⟨pin, le_rfl, alt ▸ h.pos.trans_le ht, ?_⟩
  rw [alt, sub_zero]
  exact ⟨h.fits act, .of_le h.pos.le ht⟩

end Season

/-! ## Linear tests and the geometric brief -/

section
omit [Request] [Design] [Forecast]
open Plane

/-- (constant, slope); avoid collapsing at a new stick's slope v. -/
def Pass (e v : K) (t : K × K) : Prop :=
  e * t.2 ≲ₖ t.1 - t.2 * v

def compareSlope (s : Stick) : K × K := (s.2, 1)

def avoidPin (q x : Pin) : K × K := (x.1 - q.1, x.2 - q.2)

/-- Test at two older sticks' crossing, clearing denominators. -/
def avoidCross (q : Pin) (s t : Stick) : K × K :=
  (s.2 * miss t q - t.2 * miss s q, miss t q - miss s q)

lemma pass_compare (e v) (s) (h : Pass e v (compareSlope s)) :
    e ≲ₖ v - s.2 := by
  refine KBound.trans ?_ (neg_sub_same v s.2).2
  simpa only [Pass, compareSlope, mul_one, one_mul] using h

lemma pass_pin {e} {r : Stick} {x} (h : Pass e r.2 (avoidPin r.1 x)) :
    e * (x.2 - r.1.2) ≲ₖ miss r x := by
  rw [show miss r x = x.1 - r.1.1 - (x.2 - r.1.2)*r.2 by unfold miss; ring]
  exact h

end

variable {n : Node b.page}

abbrev Gate (b : Book) := Option (Date b.page)

def threshold (a : Atlas b) : Gate b → K
  | none => 0
  | some d => level a d.val

abbrev Checkpoint (n : Node b.page) := Past n × Option ((Gate b × Bool) ⊕ Past n)

def question (a : Atlas b) (c : a.Cell) (old : Past n → Stick)
    (q : Pin) : Checkpoint n → K × K
  | (r, none) => compareSlope (old r)
  | (r, some (.inl (d,k))) =>
    avoidPin q ((chart a c).hit (old r) (threshold a d) k)
  | (r, some (.inr s)) => avoidCross q (old r) (old s)

structure Origin (a : Atlas b) (n : Node b.page) (c : a.Cell)
    (old : Past n → Stick) (q : Pin) : Prop where
  size : (chart a c).Sized q
  alt : (chart a c).alt q = start a c n
  root : n.prev? = none → q.2 = 0
  kid {r k} (he : n.prev? = some (r,k)) :
    q = (chart a c).hit (old ⟨r, prev_older he⟩) (level a n.date.val) k

structure Plot (a : Atlas b) (n : Node b.page) (c : a.Cell)
    (old : Past n → Stick) (q : Pin) (v : Leg n.kind → K) : Prop
    extends Origin a n c old q where
  pin (k) : (chart a c).Pinned (q, v k)
  passes (k t) : Pass (chart a c).e (v k) (question a c old q t)
  pair {k k'} : k ≠ k' → (chart a c).e ≲ₖ v k - v k'

def brief (a : Atlas b) : Brief a := Plot a

/-! ### Readability -/

section
omit [Request] [Design] [Forecast]
open Plane

variable {C : Tablet} {x y : C → Pin} {f g : C → Stick}

lemma lifts_miss (hf : Lifts f) (hx : Lifts x) : Lifts (fun c => miss (f c) (x c)) :=
  (hx.fst.sub (hf.snd.mul hx.snd)).sub (hf.fst.fst.sub (hf.snd.mul hf.fst.snd))

lemma lifts_cross (hx : Lifts x) (hf : Lifts f) (hg : Lifts g) :
    Lifts (fun c => avoidCross (x c) (f c) (g c)) :=
  have a := lifts_miss hf hx
  have b := lifts_miss hg hx
  ((hf.snd.mul b).sub (hg.snd.mul a)).pair (b.sub a)

lemma lifts_pin (hx : Lifts x) (hy : Lifts y) :
    Lifts (fun c => avoidPin (x c) (y c)) :=
  (hy.fst.sub hx.fst).pair (hy.snd.sub hx.snd)

end

namespace Season

variable (h : Season a) {f : a.Cell → Stick}
include h

lemma vertex (hf : Lifts f) : Lifts fun c => (chart a c).vertex (f c) :=
  (h.A.mul hf.snd).div ((LiftsOn.const _).mul h.B)
    (fun _ _ => mul_ne_zero (by norm_num) (h.sound _).pb.ne')

lemma top (hf : Lifts f) : Lifts fun c => (chart a c).top (f c) :=
  ((h.A.mul hf.fst.fst).sub (h.B.mul (hf.fst.snd.pow _))).add
    (h.B.mul (((h.vertex hf).sub hf.fst.snd).pow _))

lemma hit (hf : Lifts f) (d k) : Lifts fun c => (chart a c).hit (f c) d k := by
  have r : Lifts fun c => (chart a c).radius (f c) d :=
    (((h.top hf).sub (.const _)).div h.B (fun _ _ => (h.sound _).pb.ne')).sqrt
  have s : Lifts fun c => ((chart a c).hit (f c) d k).2 := by
    cases k
    · exact (h.vertex hf).sub r
    · exact (h.vertex hf).add r
  exact (hf.fst.fst.add (hf.snd.mul (s.sub hf.fst.snd))).pair s

lemma tangent {q} (hq : Lifts q) : Lifts fun c => (chart a c).tangent (q c) :=
  (((LiftsOn.const _).mul h.B).mul hq.snd).div h.A (fun _ _ => (h.sound _).pa.ne')

lemma axis (j) :
    Lifts (fun c => (chart a c).axis (start a c (.root j))) :=
  have w : Lifts fun c => start a c (.root j) :=
    ((LiftsOn.const _).sub h.read.rho).mul (.const _)
  (w.div h.A (fun _ _ => (h.sound _).pa.ne')).pair (.const _)

lemma query {q} {old : a.Cell → Past n → Stick} (hq : Lifts q)
    (lift : ∀ r, Lifts (fun c => old c r)) (k) :
    Lifts fun c => question a c (old c) (q c) k := by
  rcases k with ⟨r, _|⟨⟨d,k⟩|s⟩⟩
  · exact (lift r).snd.pair (.const _)
  · exact lifts_pin hq (h.hit (lift r) (threshold a d) k)
  · exact lifts_cross hq (lift r) (lift s)

end Season

/-! ## Choosing slope intervals -/

section
omit [Request] [Design] [Forecast]

def Hit (s : Span) (v : K) : Prop := |v - s.center| < s.radius

lemma hit_self {s} (h : 0 < s.radius) : Hit s s.center := by simpa only [Hit, sub_self, abs_zero]

/-- Pick the better side for a linear test, shrinking radius by a factor 4. -/
lemma shrink {u r f g v : K}
    (h : |f - g*(u-r/2)| ≤ |f - g*(u+r/2)|)
    (hv : |v - (u+r/2)| < |r|/4) :
    |v-u| < |r| ∧ r*g ≲ₖ f - g*v := by
  have l : |u+r/2-u| = |r|/2 := by
    rw [add_sub_cancel_left, abs_div, abs_of_pos (show (0:K) < 2 by norm_num)]
  refine ⟨(abs_sub_le _ _ _).trans_lt ((add_lt_add_of_lt_of_le hv l.le).trans_le ?_), ?_⟩
  · linarith only [abs_nonneg r]
  have pair : |r*g| ≤ |f - g*(u+r/2)| + |f - g*(u+r/2)| :=
    calc
      _ = |(f - g*(u-r/2)) - (f - g*(u+r/2))| := by congr 1; ring
      _ ≤ _ := (abs_sub ..).trans (add_le_add_left h _)
  have up : |f - g*(u+r/2)| ≤ |f - g*v| + |r*g|/4 := by
    rw [show f - g*(u+r/2) = (f - g*v) + (v - (u+r/2))*g by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul, mul_div_right_comm]
    gcongr
  have lo : |r*g| ≤ 4 * |f - g*v| := by linarith only [pair, up]
  exact (abs_bound lo).trans (same_four.1.mul_left (.abs .rfl))

variable {C : Tablet} {e : K}

/-- Narrow to a box passing the test; maintain lifts. -/
lemma narrow {r : K} {u} {t : C → K × K} (hr : 0 < r) (ru : Lifts u) (rt : Lifts t) :
    ∃ w, Lifts w ∧
      ∀ c v, Hit ⟨w c, r/4⟩ v → Hit ⟨u c, r⟩ v ∧ Pass r v (t c) := by
  classical
  have plus := ru.add (.const (r/2))
  have minus := ru.sub (.const (r/2))
  obtain ⟨k, lift, d⟩ := branch ((rt.fst.sub (rt.snd.mul plus)).abs.sub
    (rt.fst.sub (rt.snd.mul minus)).abs)
  refine ⟨_, lift.if_then_else plus minus, ?_⟩
  intro c v
  dsimp only [Hit]
  obtain ⟨a,b⟩ := d c trivial
  split
  · intro h
    have h' := shrink (sub_nonneg.mp (a (by assumption))) (v := v)
    rw [abs_of_pos hr] at h'
    exact h' h
  · intro h
    have h' := @shrink _ (u c) (-r) (t c).1 (t c).2 v
    rw [neg_div, sub_neg_eq_add, ← sub_eq_add_neg, abs_neg, abs_of_pos hr, neg_mul] at h'
    obtain ⟨k, l⟩ := h' (sub_nonpos.mp (le_of_not_gt (mt b (by assumption)))) h
    exact ⟨k, (ksame_neg _).2.trans l⟩

lemma many_tests {J : Type} {t : J → C → K × K} {u}
    (he : 0 < e) (ru : Lifts u) (rt : ∀ j, Lifts (t j)) (l : List J) :
    ∃ w r, Lifts w ∧ 0 < r ∧ r ≐ₖ e ∧
      ∀ c v, Hit ⟨w c, r⟩ v → Hit ⟨u c, e⟩ v ∧ (∀ j ∈ l, Pass e v (t j c)) := by
  induction l with
  | nil => exact ⟨_, _, ru, he, .rfl, fun _ _ h => ⟨h, by simp⟩⟩
  | cons j _ ih =>
    obtain ⟨_, _, rw, hr, hr', holds⟩ := ih
    obtain ⟨_, rw', holds'⟩ := narrow hr rw (rt j)
    refine ⟨_, _, rw', div_pos hr (by norm_num), div_same hr' same_four, fun c v h => ?_⟩
    obtain ⟨hv, hj⟩ := holds' c v h
    obtain ⟨g, H⟩ := holds c v hv
    exact ⟨g, List.forall_mem_cons.mpr ⟨(hr'.2.mul .rfl).trans hj, H⟩⟩

/-- Span for allocating the i'th leg. -/
def slot (u e : K) (i : ℕ) : Span :=
  ⟨u + 4*i*e, e⟩

lemma slot_near {u i v} (h : Hit (slot u e i) v) :
    v - u ≲ₖ e := by
  have four : (4*i : K) ≲ₖ 1 :=
    same_four.1.mul_left (by simpa only [map_natCast] using
      (KBound.real (b := Ultra.Budget.base) i))
  dsimp only [Hit, slot] at h
  have k := (abs_bound h.le).add (four.mul_left (.refl e))
  rwa [← sub_sub, sub_add_cancel] at k

lemma slot_gap {u i v j w} (he : 0 < e) (hi : Hit (slot u e i) v) (hj : Hit (slot u e j) w)
    (hne : i ≠ j) : e ≲ₖ v - w := by
  have aux {i v j w} (hi : Hit (slot u e i) v) (hj : Hit (slot u e j) w)
      (hne : j < i) : e ≲ₖ v-w := by
    have hij : (j:K)+1 ≤ i := by exact_mod_cast hne
    have h := mul_le_mul_of_nonneg_right hij he.le
    dsimp only [Hit, slot] at hi hj
    exact .of_le he.le (by linarith only [he, h, (abs_lt.mp hi).1, (abs_lt.mp hj).2])
  rcases lt_or_gt_of_ne hne with l|l
  · exact (aux hj hi l).trans (neg_sub_same w v).1
  · exact aux hi hj l

end

/-! ## Playing the brief -/

namespace Season
variable (h : Season a)
include h

lemma boxes {q} {old : a.Cell → Past n → Stick} (lift : Lifts q)
    (past : ∀ r, Lifts (fun c => old c r))
    (origin : ∀ c, a.works c n.job → Origin a n c (old c) (q c)) :
    ∃ s, Ranges a n s ∧ ∀ c, a.works c n.job → ∀ v, (∀ k, Hit (s c k) (v k)) →
      Plot a n c (old c) (q c) v := by
  classical
  let e := (K.sqrt (K.sqrt a.stretch))⁻¹
  have he : 0 < e := inv_pos.mpr (K.sqrt_pos.mpr (K.sqrt_pos.mpr h.pos))
  let seg (i : Leg n.kind) (c : a.Cell) :=
    slot ((chart a c).tangent (q c)) e (Fintype.equivFin _ i).val
  have lane (i) : Lifts (fun c => (seg i c).center) := (h.tangent lift).add (.const _)
  choose w r read pos same keeps using fun i =>
    many_tests he (lane i) (h.query lift past) Finset.univ.toList
  let s (c) : Box n := fun i => ⟨w i c, r i⟩
  have pin {c} (hc : a.works c n.job) i {v} (hv : Hit (s c i) v) :
      (chart a c).Pinned (q c, v) :=
    ⟨h.sound c, (origin c hc).size, slot_near (keeps i c v hv).1⟩
  refine ⟨s, ⟨read, fun _ => .const _, ?_⟩, ?_⟩
  · intro c hc i
    exact ⟨(pin hc i (hit_self (pos i))).slope_price, pos i,
      low_from (h.sound c).ce.low (same i).2⟩
  · intro c hc v hv
    refine ⟨origin c hc, fun i => pin hc i (hv i),
      fun i j => (keeps i c _ (hv i)).2 j (by simp), ?_⟩
    intro i j ne
    refine slot_gap he (keeps i c _ (hv i)).1 (keeps j c _ (hv j)).1 ?_
    exact fun eq => ne ((Fintype.equivFin _).injective (Fin.ext eq))

lemma origin (t : Plan a) (lift : ∀ r, Lifts fun c => t.stick c r)
    (past : ∀ n', Older n' n → (brief a).At t n') :
    ∃ q, Lifts q ∧ ∀ c, a.works c n.job →
      Origin a n c (fun r => t.stick c r) (q c) := by
  cases n using Node.cases with
  | root j =>
    refine ⟨_, h.axis j, fun c hc =>
      ⟨(h.sound c).axis_sized (h.fits hc), (h.sound c).axis _, fun _ => rfl, ?_⟩⟩
    intro r k e; cases e
  | kid r k d later =>
    refine ⟨_, h.hit (lift r) (level a d.val) k, fun c hc => ?_⟩
    have act : a.works c r.node.job := hc
    have g := past r.node ⟨rfl, rank_lt later⟩ act
    have p : (chart a c).Pinned (t.stick c r) := g.pin r.leg
    have u := h.reach act p g.alt later
    refine ⟨u.hit_sized k, u.hit_alt k, (fun e => by cases e), ?_⟩
    intro r' k' e; cases e; rfl

lemma playable : (brief a).Playable := by
  intro n t lift past
  obtain ⟨_, l, p⟩ := h.origin t lift past
  obtain ⟨_, ranges, g⟩ := h.boxes l (fun r => lift _) p
  exact ⟨_, _, l, ranges, g⟩

end Season

/-! ## Reading the blacklist -/

section
omit [Request] [Design] [Forecast]
namespace Plane

variable {p : Plane} {r s t : Stick} {x y q : Pin} {w : ℝ}

lemma miss_sub (s t : Stick) (q x) :
    miss s q - miss t q =
      miss s x - miss t x + (t.2 - s.2) * (q.2 - x.2) := by
  unfold miss; ring

lemma same_sub (h : r.1 = s.1) (q) :
    (q.2 - r.1.2) * (s.2 - r.2) = miss r q - miss s q := by
  unfold miss; rw [h]; ring

def Close (w : ℝ) (x y : Pin) := Price w (x.1 - y.1) ∧ Price w (x.2 - y.2)

lemma Pinned.close (h : p.Pinned r)
    (missed : Price w (miss r q)) (center : miss r x = 0) (ds : Price w (q.2-x.2)) :
    Close w q x := by
  refine ⟨?_, ds⟩
  have dx := h.slope_price.mul ds
  rw [zero_add] at dx
  have eq : q.1 - x.1 = miss r q + r.2 * (q.2-x.2) := by
    unfold miss at *
    linear_combination -center
  rw [eq]; exact missed.add dx

lemma Pinned.same (h : p.Pinned r)
    (eq : r.1 = s.1) (sep : Low 0 (s.2-r.2))
    (m : Price w (miss r q)) (n : Price w (miss s q)) : Close w q r.1 :=
  h.close m (sub_self _) (cancel_price sep (by rw [same_sub eq]; exact m.sub n))

/-- Crossing test. If the new ray comes to an older pair crossing,
then the crossing is near the new ray's pin. -/
lemma Pinned.cross (h : p.Pinned r) (hs : p.Pinned s) (ht : p.Pinned t)
    (test : Pass p.e r.2 (avoidCross r.1 s t)) (sep : Low 0 (s.2 - t.2))
    (mr : Price w (miss r q)) (ms : Price w (miss s q)) (mt : Price w (miss t q)) :
    Close w q r.1 := by
  let det := (s.2 - r.2)*(miss t q - miss r q) - (t.2 - r.2)*(miss s q - miss r q)
  have price_det : Price w det := by
    rw [← zero_add w]
    exact ((hs.slope_price.sub h.slope_price).mul (mt.sub mr)).sub
      ((ht.slope_price.sub h.slope_price).mul (ms.sub mr))
  have ds := miss_sub s r q r.1
  have dt := miss_sub t r q r.1
  rw [show miss r r.1 = 0 from sub_self _, sub_zero] at ds dt
  have k : Price w (miss t r.1 - miss s r.1) := by
    unfold det at price_det
    rw [ds, dt] at price_det
    apply cancel_price h.ce.low
    rw [mul_comm]
    apply priced _ test
    convert price_det using 1
    dsimp only [avoidCross]
    ring
  apply h.close mr (sub_self _)
  apply cancel_price sep
  rw [mul_comm, eq_sub_of_add_eq' (miss_sub t s q r.1).symm]
  exact (mt.sub ms).sub k

lemma Reaches.choke {D} (h : p.Reaches r D)
    (m : Price w (miss r q)) (d : Price w (p.alt q - D)) :
    ∃ k, Close w q (p.hit r D k) := by
  obtain ⟨k, g⟩ := h.approach q
  refine ⟨k, h.close m (hit_miss ..) (cancel_price h.cL.low ?_)⟩
  rw [mul_comm]
  exact priced ((priced m (h.a.1.mul_left .rfl)).sub d) g

/-- Two different slopes through the same pin cannot both
be used after a definite altitude drop. -/
lemma Pinned.same_drop (h : p.Pinned r) (eq : r.1 = s.1)
    (sep : p.e ≲ₖ s.2-r.2)
    (m : miss r q ≺ₖ p.e) (n : miss s q ≺ₖ p.e) :
    p.alt r.1 - p.alt q ≺ₖ 1 := by
  have ds : q.2 - r.1.2 ≺ₖ 1 := by
    apply (mul_kstrict_mul_iff_right (sep.nz h.pos.ne')).mp
    rw [one_mul, same_sub eq]
    exact (m.sub n).trans_bound sep
  have dv := ds.sub h.tilt
  rw [Plane.tilt, sub_sub_sub_cancel_right] at dv
  rw [h.profile r q]
  convert ((h.rise.add (mul_tiny (m.trans h.tiny) h.a.1)).sub
    (mul_tiny (mul_tiny dv dv.bound) h.b.1)).neg using 1
  ring

lemma Reaches.same {D} (h : p.Reaches r D)
    (eq : r.1 = s.1) (sep : p.e ≲ₖ s.2-r.2)
    (m : miss r q ≲ₖ 1) (n : miss s q ≲ₖ 1) (d : p.alt q - D ≲ₖ 1) :
    False := by
  have k := (h.far q m d).2.mul sep
  rw [same_sub eq, mul_comm p.L] at k
  exact h.wide (k.trans (m.sub n))

/-- Different pins. Use the tests at the older stick's hit. Even an
altitude error of order 1 does not affect clearance: with an order-T
drop, coming within order 1 of a hit would contradict the test. -/
lemma Reaches.block {D} (h : p.Reaches r D) (g : p.Reaches s D)
    (test : ∀ k, Pass p.e r.2 (avoidPin r.1 (p.hit s D k)))
    (m : miss r q ≲ₖ 1) (n : miss s q ≲ₖ 1) (d : p.alt q - D ≲ₖ 1) :
    False := by
  obtain ⟨k, a⟩ := g.approach q
  let x := p.hit s D k
  have err : p.L * (q.2 - x.2) ≲ₖ 1 :=
    a.trans ((g.a.1.mul_left n).sub d)
  have mx : miss r x ≲ₖ 1 := by
    have eq := miss_sub r s q x
    rw [show miss s x = 0 from hit_miss .., sub_zero] at eq
    rw [eq_sub_of_add_eq eq.symm]
    exact (m.sub n).sub (((g.slope.sub h.slope).mul .rfl).trans err)
  have d0 : p.alt x - D ≲ₖ 1 := by
    rw [show p.alt x = D from g.hit_alt k, sub_self]
    exact .zero
  exact h.wide ((KBound.rfl.mul (h.far x mx d0).2).trans ((pass_pin (test k)).trans mx))

lemma Pinned.test_at (h : p.Pinned r)
    (test : Pass p.e r.2 (avoidPin r.1 q)) (m : Price w (miss r q)) :
    Close w q r.1 := by
  refine h.close m (sub_self _) (cancel_price h.ce.low ?_)
  rw [mul_comm]
  exact priced m (pass_pin test)

lemma Pinned.shift (h : p.Pinned r) (cl : Close w q x) (mx : miss r x = 0) :
    Price w (miss r q) := by
  have k := h.slope_price.mul cl.2
  rw [zero_add] at k
  have eq : miss r q = q.1-x.1 - r.2*(q.2-x.2) := by
    unfold miss at *; linear_combination mx
  exact eq ▸ cl.1.sub k

lemma Reaches.inject {D} (h : p.Reaches r D)
    {k k'} (cl : Close w (p.hit r D k) (p.hit r D k')) (hw : 0 < w) :
    k = k' := by
  have tiny := smaller (cl.2.high hw) h.cL.low
  cases k <;> cases k'
  · rfl
  · exact False.elim (tiny (h.split.2.trans (neg_sub_same _ _).1))
  · exact False.elim (tiny h.split.2)
  · rfl

end Plane
end

/-! ## One job of the campaign -/

open Plane

def here (a : Atlas b) (c : a.Cell) (n : Node b.page) : Pin := (a.x c n, a.s c n)

def stick (a : Atlas b) (c : a.Cell) (r : Ray b.page) : Stick :=
  (here a c r.node, (a.line c r).vX)

/-- Complete geometric guarantees at a job. -/
structure SetUp (a : Atlas b) (c : a.Cell) (j : Job b.page) : Prop extends Season a where
  active : a.works c j
  plot {n : Node b.page} : n.job = j → Plot a n c (fun r => stick a c r)
    (here a c n) (fun k => (stick a c (n.ray k)).2)
  z {r : Ray b.page} : r.node.job = j → Price b.narrow (a.line c r).vZ

namespace SetUp

variable {j : Job b.page} (h : SetUp a c j)
variable {r s t : Ray b.page} {q : Pin} {w : ℝ}
include h

lemma act (hj : n.job = j) : a.works c n.job :=
  hj.symm ▸ h.active

lemma pin (hr : r.node.job = j) : (chart a c).Pinned (stick a c r) :=
  (h.plot hr).pin r.leg

lemma reaches (hr : r.node.job = j) {d} (lt : r.node.date < d) :
    (chart a c).Reaches (stick a c r) (level a d.val) :=
  h.reach (h.act hr) (h.pin hr) (h.plot hr).alt lt

lemma kid (hr : r.node.job = j) (k d lt) :
    here a c (.kid r k d lt) = (chart a c).hit (stick a c r) (level a d.val) k :=
  (h.plot (n := .kid r k d lt) hr).kid (Node.prev_kid ..)

lemma kid_miss (hr : r.node.job = j) (k d lt) :
    miss (stick a c r) (here a c (.kid r k d lt)) = 0 := by
  rw [h.kid hr]; exact hit_miss ..

lemma test_hit (hr : r.node.job = j) (old : Older s.node r.node) (d k) :
    Pass (chart a c).e (stick a c r).2
      (avoidPin (here a c r.node) ((chart a c).hit (stick a c s) (threshold a d) k)) :=
  (h.plot hr).passes r.leg (⟨s,old⟩, some (.inl (d,k)))

lemma sep_one (hr : r.node.job = j) (old : Older s.node r.node) :
    (chart a c).e ≲ₖ (stick a c r).2 - (stick a c s).2 :=
  pass_compare _ _ _ ((h.plot hr).passes r.leg (⟨s,old⟩, none))

lemma sep (hr : r.node.job = j) (hs : s.node.job = j) (ne : r ≠ s) :
    (chart a c).e ≲ₖ (stick a c r).2 - (stick a c s).2 := by
  by_cases eq : r.node = s.node
  · cases r; cases s; cases eq
    exact (h.plot hr).pair (fun e => ne (by cases e; rfl))
  rcases rank_order (hr.trans hs.symm) eq with g|g
  · exact (h.sep_one hs g).trans (neg_sub_same _ _).1
  · exact h.sep_one hr g

lemma slope (hr : r.node.job = j) (hs : s.node.job = j) (ne : r ≠ s) :
    Low 0 ((stick a c r).2 - (stick a c s).2) :=
  low_from (h.sound c).ce.low (h.sep hr hs ne)

lemma separate (hr : r.node.job = j) (hs : s.node.job = j) (d)
    (rr : (chart a c).Reaches (stick a c r) (threshold a d))
    (rs : (chart a c).Reaches (stick a c s) (threshold a d))
    (err : (chart a c).alt q - threshold a d ≲ₖ 1)
    (mr : miss (stick a c r) q ≲ₖ 1)
    (ms : miss (stick a c s) q ≲ₖ 1) :
    r = s := by
  by_contra ne
  by_cases eq : r.node = s.node
  · exact rr.same (s := stick a c s) (congrArg (here a c) eq)
      (h.sep hs hr (Ne.symm ne)) mr ms err
  rcases rank_order (hr.trans hs.symm) eq with g|g
  · exact rs.block rr (h.test_hit hs g d) ms mr err
  · exact rr.block rs (h.test_hit hr g d) mr ms err

/-- A pre-d ray at a child center on choke d must be the incoming ray. -/
lemma early_ray (hr : r.node.job = j) (hs : s.node.job = j)
    {k d lt} (later : s.node.date < d)
    (ms : miss (stick a c s) (here a c (.kid r k d lt)) ≲ₖ 1) : r = s :=
  h.separate hr hs (some d) (h.reaches hr lt) (h.reaches hs later) (by
    rw [h.kid hr, (h.reaches hr lt).hit_alt, threshold, sub_self]
    exact .zero)
    (by rw [h.kid_miss hr]; exact .zero) ms

omit h in
lemma date_ge (hn : n.job = j) : j.date ≤ n.date :=
  hn ▸ n.birth

omit h in
lemma first_node (hn : n.job = j) (first : n.date ≤ j.date) :
    n = Node.root j := by
  cases n using Node.cases with
  | root j' => exact congrArg Node.root hn
  | kid r _ _ lt =>
    exact False.elim ((date_ge (n := r.node) hn).not_gt (lt.trans_le first))

lemma center_after (hn : n.job = j) (after : j.date < n.date) :
    (chart a c).alt (here a c n) = level a n.date.val := by
  rw [(h.plot hn).alt]
  cases n using Node.cases with
  | root j' => exact False.elim (after.ne' (congrArg Job.date (show j'=j from hn)))
  | kid => rfl

lemma not_later (hn : n.job = j) (hr : r.node.job = j)
    (m : miss (stick a c r) (here a c n) ≺ₖ 1) : r.node.date ≤ n.date := by
  by_contra! lt
  obtain ⟨d, gap⟩ := h.dropped (h.act hn) lt
  have k := (h.pin hr).excess m
  have ea : (chart a c).alt (stick a c r).1 = _ :=
    h.center_after hr ((date_ge hn).trans_lt lt)
  rw [(h.plot hn).alt, ea, max_eq_left (sub_nonneg.mpr d.le)] at k
  exact h.long (gap.2.trans k.bound)

lemma no_twins (hr : r.node.job = j) (hn : n.job = j)
    {k d lt} (eq : n.date = d) (hw : 0 < w)
    (cl : Close w (here a c (.kid r k d lt)) (here a c n)) :
    n = .kid r k d lt := by
  cases n using Node.cases with
  | root j' =>
    exfalso
    have ej : j.date = d :=
      (congrArg Job.date (show j'=j from hn)).symm.trans eq
    exact (date_ge hr).not_gt (lt.trans_eq ej.symm)
  | kid s k' d' lt' =>
    change d' = d at eq
    subst d'
    have hs : s.node.job = j := hn
    have ms := (h.pin hs).shift cl (h.kid_miss hs ..)
    have same := h.early_ray hr hs lt' (smaller (ms.high hw) ExactPrice.one.low).bound
    subst s
    rw [h.kid hr, h.kid hr] at cl
    cases (h.reaches hr lt).inject cl hw
    rfl

lemma incident (hn : n.job = j) (hr : r.node.job = j)
    (m : High 0 (miss (stick a c r) (here a c n))) :
    r.node = n ∨ ∃ k, n.prev? = some (r,k) := by
  have mm := smaller m ExactPrice.one.low
  have le := h.not_later hn hr mm
  cases n using Node.cases with
  | root j' =>
    change j' = j at hn
    subst j'
    exact .inl (first_node hr le)
  | kid s k d lt =>
    change r.node.date ≤ d at le
    have hs : s.node.job = j := hn
    rcases le.lt_or_eq with older|eq
    · cases h.early_ray hs hr older mm.bound
      exact .inr ⟨k,rfl⟩
    · have old : Older s.node r.node := ⟨hs.trans hr.symm, rank_lt (lt.trans_eq eq.symm)⟩
      obtain ⟨w, hw, mw⟩ := m
      refine .inl (h.no_twins hs hr eq hw ((h.pin hr).test_at ?_ mw))
      rw [h.kid hs]
      exact h.test_hit hr old (some d) k

lemma third (hr : r.node.job = j) (hs : s.node.job = j) (ht : t.node.job = j)
    (rs : r ≠ s) (st : s ≠ t) (rt : r ≠ t)
    (mr : Price w (miss (stick a c r) q))
    (ms : Price w (miss (stick a c s) q))
    (mt : Price w (miss (stick a c t) q))
    (sr : rank s.node ≤ rank r.node)
    (tr : rank t.node ≤ rank r.node) :
    ∃ n : Node b.page, n.job = j ∧ Close w q (here a c n) := by
  refine ⟨_, hr, ?_⟩
  rcases sr.eq_or_lt with eq|lt
  · exact (h.pin hr).same (s := stick a c s)
      (congrArg (here a c) (rank_inj eq.symm)) (h.slope hs hr (Ne.symm rs)) mr ms
  rcases tr.eq_or_lt with eq|lt'
  · exact (h.pin hr).same (s := stick a c t)
      (congrArg (here a c) (rank_inj eq.symm)) (h.slope ht hr (Ne.symm rt)) mr mt
  exact (h.pin hr).cross (h.pin hs) (h.pin ht)
    ((h.plot hr).passes r.leg (⟨s, hs.trans hr.symm, lt⟩, some (.inr ⟨t, ht.trans hr.symm, lt'⟩)))
    (h.slope hs ht st) mr ms mt

lemma exit (hr : r.node.job = j) (hs : s.node.job = j)
    (d : |(chart a c).alt q| ≤ 1e-4)
    (mr : miss (stick a c r) q ≺ₖ (chart a c).e)
    (ms : miss (stick a c s) q ≺ₖ (chart a c).e) :
    r = s := by
  by_cases last : j.date.val = Rung.steps b.page
  · have first (n : Node b.page) : n.date ≤ j.date := by
      rw [Fin.le_def, last]; exact Nat.lt_succ_iff.mp n.date.isLt
    have eq := (first_node hr (first _)).trans (first_node hs (first _)).symm
    by_contra ne
    have k := (h.pin hr).same_drop (s := stick a c s)
      (congrArg (here a c) eq) (h.sep hs hr (Ne.symm ne)) mr ms
    have rise : (1:K)/10 ≤ (chart a c).alt (stick a c r).1 - (chart a c).alt q := by
      refine le_trans (by norm_num : (1:K)/10 ≤ 0.12 - 1e-4)
        (sub_le_sub ((h.tall (h.act hr)).trans_eq (h.plot hr).alt.symm)
          ((le_abs_self _).trans d))
    have k' := kstrict_one_iff.mp k (1/10) (by norm_num)
    rw [map_div₀, map_one, map_ofNat] at k'
    exact k'.not_ge (rise.trans (le_abs_self _))
  have at_end {r : Ray b.page} (hr : r.node.job = j) :=
    h.reaches_end (h.act hr) (h.pin hr) (h.plot hr).alt (by rw [hr]; exact last)
  refine h.separate hr hs none (at_end hr) (at_end hs) ?_
    (mr.trans (h.sound c).tiny).bound (ms.trans (h.sound c).tiny).bound
  rw [threshold, sub_zero]; exact abs_bound (d.trans (by norm_num))

end SetUp

omit [Request] [Design] [Forecast] in
def foot (q : KV 4) : Pin := (q 2, q 3)

lemma deep (a : Atlas b) (c q) :
    a.deep c q = (chart a c).alt (foot q) * b.δ^2 := by
  dsimp only [chart, foot, Atlas.deep, Plane.alt]
  have d := (delta_pos (b := b)).ne'
  field_simp

namespace SetUp

variable {j : Job b.page} (h : SetUp a c j)
variable {r : Ray b.page} {q : KV 4}
include h

lemma day (d) :
    (d - a.penDay c q)*a.stretch = (chart a c).alt (foot q) - level a d := by
  have t := h.pos.ne'
  have b0 := (delta_pos (b := b)).ne'
  unfold penDay FieldData.day level
  rw [deep, mul_div_mul_right _ _ (pow_ne_zero 2 b0)]
  field_simp
  ring

lemma line (hr : r.node.job = j) : a.LineOK c r := by
  have p := h.pin hr
  refine ⟨h.z hr, p.slope_price, ?_, ?_, ?_⟩
  · intro q _ m
    have k := p.excess (q := foot q) (smaller m ExactPrice.one.low)
    change max (_ - (chart a c).alt (here a c r.node)) _ ≺ₖ _ at k
    rw [(h.plot hr).alt] at k
    rw [← mul_kstrict_mul_iff_right h.pos.ne', inv_mul_cancel₀ h.pos.ne',
        max_mul_of_nonneg _ _ h.pos.le, zero_mul, h.day]
    exact k
  · intro q _ m lo
    rw [deep, ← neg_one_mul] at lo
    have k := p.size (q := foot q) (smaller m ExactPrice.one.low).bound
      (le_of_mul_le_mul_right lo (pow_pos delta_pos _))
    exact ⟨k.s.trans_strict p.short, k.x.trans_strict (times_sq h.long)⟩
  · intro d later q _ w _ m date
    have k := date.neg.mul h.stretch
    rw [add_zero, neg_sub, h.day] at k
    obtain ⟨side, hx⟩ := (h.reaches hr later).choke (q := foot q) m k
    rw [← h.kid hr side d later] at hx
    exact ⟨side, hx⟩

lemma gap : a.Gap c j where
  tall hn := by
    rw [Maker.depth_eq]
    exact mul_le_mul_of_nonneg_right (h.tall (h.act hn)) (sq_nonneg _)
  slope hr := (h.pin hr).slope.trans_strict (h.sound c).short
  exit hr hs _ _ d m k := by
    rw [deep, abs_mul, abs_of_nonneg (sq_nonneg b.δ)] at d
    exact h.exit hr hs (le_of_mul_le_mul_right d (pow_pos delta_pos _))
      ((abs_bound m).trans_strict (h.sound c).narrow)
      ((abs_bound k).trans_strict (h.sound c).narrow)

lemma turf : a.TurfOK c j where
  line := h.line
  slope := h.slope
  root := (h.plot (n := .root j) rfl).root rfl
  center hn := by
    intro i
    fin_cases i
    · exact Price.zero
    · exact Price.zero
    · exact priced h.stretch (h.plot hn).size.x
    · exact priced (h.sound c).cL.price (h.plot hn).size.s
  depth hn := by
    rw [deep, Maker.depth_eq]
    exact congrArg (· * _) (h.plot hn).alt
  prev := by
    intro n hn r k e
    change miss (stick a c r) (here a c n) = 0
    rw [(h.plot hn).kid e]; exact hit_miss ..
  incidence := h.incident
  triple := by
    intro r s t hr hs ht rs st rt q w _ mr ms mt
    change ∃ n : Node b.page, n.job = j ∧ Close w (foot q) (here a c n)
    rcases le_total (rank s.node) (rank r.node) with sr|ls
    · rcases le_total (rank t.node) (rank r.node) with tr|lt
      · exact h.third hr hs ht rs st rt mr ms mt sr tr
      · exact h.third ht hr hs (Ne.symm rt) rs (Ne.symm st) mt mr ms lt (sr.trans lt)
    · rcases le_total (rank t.node) (rank s.node) with ts|lt
      · exact h.third hs ht hr st (Ne.symm rt) (Ne.symm rs) ms mt mr ts ls
      · exact h.third ht hr hs (Ne.symm rt) rs (Ne.symm st) mt mr ms (ls.trans lt) lt
  exit hr hs _ _ d m k := by
    rw [deep, abs_mul, abs_of_nonneg (sq_nonneg b.δ)] at d
    exact h.exit hr hs (le_of_mul_le_mul_right d (pow_pos delta_pos _))
      (smaller m (h.sound c).ce.low)
      (smaller k (h.sound c).ce.low)

end SetUp

/-! ## Completing the Maker -/

variable [FrameTheory] {i : Program b} {R : Rewards a} {t : Plan a}

lemma Campaign.clearance (h : Campaign i R (brief a) t) : Clear t.layout := by
  intro c j g
  have setup : SetUp t.layout c j := by
    refine ⟨h.visible.season, g, ?_, ?_⟩
    · intro n hn
      have p := h.at_node n (show a.works c n.job from hn.symm ▸ g)
      exact ⟨⟨p.size, p.alt, p.root, p.kid⟩, p.pin, p.passes, p.pair⟩
    · intro r hr
      exact (h.ray r (hr.symm ▸ g)).z
  exact ⟨setup.turf, setup.gap⟩

omit [Zoom] in
/-- Make an atlas with credentials. -/
theorem build [Test] [Wire] [Chirp] [Cutter]
    [ArcTheory] [TransferTheory] [FilterTheory] : Maker := by
  constructor
  intro _ b ready tests tc family r s sprite o assay
  have data : Data (b := b) ⟨r,tests,tc,s,o⟩ := ⟨ready, family, sprite, assay⟩
  obtain ⟨a, open_stage⟩ := stage data
  obtain ⟨t, h⟩ := campaign open_stage open_stage.promises open_stage.season.playable
  exact ⟨t.layout, Cutter.cut (h.record h.clearance)⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Place.Maker.build

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Maker
