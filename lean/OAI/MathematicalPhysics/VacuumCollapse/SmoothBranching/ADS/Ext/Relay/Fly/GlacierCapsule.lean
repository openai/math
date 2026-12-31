module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Ripple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Glacier.Season
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.Sidewall

/-!
# Moving into contacts, local analysis on both years

See ADS `rgeo` and `dann`.

* Shear: Moving into a cap
* Capsule: Contacts of the glider layer
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Chill KSolve

/-!
# Shear: Moving into a cap

Geometry to handle overlaps between glider and cap layers
(ADS rgeo). Here we verify:

* They overlap liberally where they should (e.g. a view near
  a mouth gives access to cap-supplied certificates);
* Near an exposed edge of the cap that the glider layer can
  meet, we give a kernel of good directions for going into the
  cap; we show it both contains decreasing-depth tests and can
  accommodate the velocities of glider walks heading away from
  their hinge.

For the latter we need to recognize direction in a cap chart.
This chart just uses pocket coordinates like ours, with possible
reversal. We include the argument taking into account the choice
of lifts of the angles.

-/

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo

open Rim ZoomCalc.BigZ Filter
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Block]

/-- Directions certified at a point for all possibly exposed shallow cap
edges. -/
def Kernel [Zoom] (h : Hall K) (x τ : K4) : Prop :=
  ∀ a, Patch h x a → Rim.Stone.v (stone h) a ≤ 0.1 →
    0.7 ≤ |Rim.Stone.z (stone h) Rim.pen a| → Inbound h a τ

end Glacier
end

section
namespace Glacier
open ZoomCalc T.Glide Rim ZoomCalc.BigZ Filter
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

namespace Shear

/-- Reverse pocket coordinates if south. -/
def mirror (b : Bool) (q : K4) : K4 :=
  if b then T.Glide.flip q else q

def sign (b : Bool) : K := if b then -1 else 1

theorem mirror_two (b) (q) : mirror b q 2 = q 2 := by cases b <;> rfl

theorem mirror_three (b) (q) : mirror b q 3 = sign b * q 3 := by
  cases b <;> simp [mirror,sign,T.Glide.flip]

theorem twice (b) (q) : mirror b (mirror b q) = q := by
  cases b
  · rfl
  · ext i
    fin_cases i <;> first | rfl | exact neg_neg _

theorem line (b) (q : K4) (t : K) (v : K4) :
    mirror b (q + t • v) = mirror b q + t • mirror b v := by
  cases b
  · rfl
  · have e (i) : -(q i + t * v i) = -q i + t * -v i := by rw [mul_neg,neg_add]
    ext i
    fin_cases i
    · exact e 0
    · exact e 1
    · rfl
    · exact e 3

theorem mirror_small [GenericTheory] (b) (q : K4) : size (mirror b q) ≤ size q := by
  apply size_pi_le (Cart.size_nonneg _)
  intro i
  refine le_trans ?_ (size_apply_le q i)
  cases b
  · exact le_rfl
  rw [Cart.size_k,Cart.size_k]
  fin_cases i <;> first | exact le_rfl | exact (abs_neg _).le

theorem abs_sign (b) : |sign b| = 1 := by cases b <;> simp [sign]

theorem band {a : Ann K} {q} (hq : q ∈ a.pocketBand) (b) :
    mirror b q ∈ a.pocketBand := by
  cases b <;> exact hq

/-! ### Turns -/

section
variable {a : Ann K} {w : ℝ} (r : a.Regular w)
include r

theorem turn_of_chart {p q} (hp : p ∈ a.pocketBand) (hq : q ∈ a.pocketBand)
    (e : a.pocketChart p = a.pocketChart q) :
    ∃ t, Turn t ∧ p 3 = q 3 + a.a * t := by
  have deck := (r.chart_eq (q := a.pocket p) (r := a.pocket q) hp hq).mp e
  refine ⟨p 3 / a.a - q 3 / a.a,deck.2.2.2,?_⟩
  rw [← sub_div,mul_div_cancel₀ _ r.a.pos.ne',add_sub_cancel]

theorem chart_of_turn {p} (hp : p ∈ a.pocketBand) {t} (ht : Turn t) :
    ∃ q ∈ a.pocketBand, a.pocketChart q = a.pocketChart p ∧ q 3 = p 3 + a.a * t := by
  obtain ⟨q,e₀,e₁,e₂,e₃⟩ : ∃ q : K4, q 0 = p 0 ∧ q 1 = p 1 ∧ q 2 = p 2 ∧
      q 3 = p 3 + a.a * t :=
    ⟨![p 0,p 1,p 2,p 3 + a.a * t],rfl,rfl,rfl,rfl⟩
  have hq : q ∈ a.pocketBand := by
    change a.Wide (a.atDepth (q 2))
    rw [e₂]
    exact hp
  refine ⟨q,hq,(r.chart_eq (q := a.pocket q) (r := a.pocket p) hq hp).mpr ?_,e₃⟩
  refine ⟨?_,?_,?_,?_⟩
  · change q 0 * _ * _ - p 0 * _ * _ = _
    rw [e₀,sub_self]
  · change Turn (q 1 * _ / _ - p 1 * _ / _)
    rw [e₁,sub_self]
    exact Gulf.Quay.turn_zero
  · change a.atDepth (q 2) - a.atDepth (p 2) = _
    rw [e₂,sub_self]
  · change Turn (q 3 / a.a - p 3 / a.a)
    rw [e₃]
    rwa [← sub_div,add_sub_cancel_left,mul_div_cancel_left₀ _ r.a.pos.ne']

omit r in
theorem sh (p q v : K4) (c) : (p + v) c - (q + v) c = p c - q c :=
  add_sub_add_right_eq_sub ..

omit r in
theorem shift (p q v : K4) :
    a.pocket (p+v) - a.pocket (q+v) = a.pocket p - a.pocket q := by
  ext i
  fin_cases i
  · change (p + v) 0 * _ * _ - _ * _ * _ = _ * _ * _ - _ * _ * _
    rw [← sub_mul,← sub_mul,sh,sub_mul,sub_mul]
  · change (p + v) 1 * _ / _ - _ * _ / _ = _ * _ / _ - _ * _ / _
    rw [← sub_div,← sub_mul,sh,sub_mul,sub_div]
  · change _ + (p + v) 2 / _ - (_ + _ / _) = _ + _ / _ - (_ + _ / _)
    rw [add_sub_add_left_eq_sub,← sub_div,sh,sub_div,add_sub_add_left_eq_sub]
  · change (p + v) 3 / _ - _ / _ = _ / _ - _ / _
    rw [← sub_div,sh,sub_div]

theorem chart_shift {p q v} (hp : p ∈ a.pocketBand) (hq : q ∈ a.pocketBand)
    (e : a.pocketChart p = a.pocketChart q)
    (hvp : p + v ∈ a.pocketBand) (hvq : q + v ∈ a.pocketBand) :
    a.pocketChart (p+v) = a.pocketChart (q+v) := by
  apply (r.chart_eq (q := a.pocket (p+v)) (r := a.pocket (q+v)) hvp hvq).mpr
  rw [shift]
  exact (r.chart_eq hp hq).mp e

theorem openBand {p} (hp : p ∈ a.pocketBand) :
    ∀ᶠ q in nhdsZ p, q ∈ a.pocketBand := by
  have he := mul_pos (sub_pos.mpr (show |a.pdag + p 2 / a.a - a.p₀| < a.wide from hp)) r.a.pos
  obtain ⟨u,low⟩ := exists_low he.ne'
  filter_upwards [eventually_high_nhdsZ u] with q hq
  have := (high_pi_iff.mp hq 2).abs_lt low
  rw [Pi.sub_apply,abs_of_pos he] at this
  change |a.pdag + q 2 / a.a - a.p₀| < a.wide
  have h := (div_lt_iff₀ r.a.pos).mpr this
  rw [← abs_of_pos r.a.pos,← abs_div,sub_div,abs_of_pos r.a.pos] at h
  ksolve [h]

end

/-! ### Angles in two chart conventions -/

def index (g : Rim.Gate) (b : Bool) : Fin 4 :=
  let i := match g with
    | .east => 0
    | .west => 1
  if b then Fin.rev i else i

omit [Zoom] in
theorem onto (i : Fin 4) : ∃ g b, index g b = i := by
  fin_cases i
  · exact ⟨.east,false,rfl⟩
  · exact ⟨.west,false,rfl⟩
  · exact ⟨.west,true,rfl⟩
  · exact ⟨.east,true,rfl⟩

variable [Request] [Design] [Block]

theorem center (h : Hall K) (g : Rim.Gate) (b : Bool) :
    ∃ t, Turn t ∧
      sign b * (stone h).center Rim.pen g = h.ann.a * (h.ann.center (index g b) + t) := by
  have e : (stone h).center Rim.pen g = h.ann.a * h.ann.center (index g false) := by
    cases g <;> rfl
  rw [e]
  cases b
  · refine ⟨0,Gulf.Quay.turn_zero,?_⟩
    simp [sign]
  · refine ⟨_,Gulf.Quay.turn_neg Gulf.Quay.turn_two_pi,?_⟩
    change -1 * _ = h.ann.a * (h.ann.center (index g false).rev + _)
    rw [D.Dial.center_rev,sub_add_eq_add_sub,add_neg_cancel,zero_sub,mul_neg,neg_one_mul]

end Shear
end Glacier
end

section
namespace Spray
open ZoomCalc T.Glide Filter ZoomCalc.BigZ Glacier Glacier.Shear
open Rim (Patch Inbound Wet stone Site vector pen)
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Block] [Zoom]
variable {h : Hall K} {w : D.Dial K} (r : Spray h w)
include r

local notation "L" => h.d ^ s 610
local notation "V" => Rim.Stone.v (stone h)
local notation "Z" => Rim.Stone.z (stone h) Rim.pen

theorem site_chart {u} (hu : u ∈ h.ann.pocketBand) (b) :
    (stone h).chart b u = h.ann.pocketChart (mirror b u) := by
  obtain ⟨_,rg⟩ := r.rg
  cases b
  · rfl
  · refine Eq.trans ?_ (rg.pocket_flip hu).symm
    change Rim.turn true (h.ann.pocketChart u) = _
    generalize h.ann.pocketChart u = x
    ext i
    fin_cases i <;> rfl

theorem site_level {a : Site K} (ha : a.u ∈ h.ann.pocketBand) :
    V a = h.level ((stone h).point a) / (L)^2 := by
  have e : (stone h).point a = h.ann.pocketChart _ := r.site_chart ha _
  have k : h.level _ = _ := r.kin.level_eq (Shear.band ha a.south)
  rw [e,k,mirror_two]
  rfl

theorem site_band {x a} (p : Patch h x a) : a.u ∈ h.ann.pocketBand :=
  r.kin.at_band (by chill r.frost [show |a.u 2 / (L)^2| ≤ 2 from p.2.1])

theorem shallow {x a} (p : Patch h x a) (hx : h.level x ≤ 3 * tip h) :
    V a ≤ 0.1 := by
  rw [r.site_level (r.site_band p),p.1]
  chill! r.frost [hx]

theorem site_vector {q a} (hq : q ∈ h.ann.pocketBand) (p : Patch h (h.ann.pocketChart q) a)
    (v) : vector h a (mirror a.south v) = T.Glide.jac h.ann.pocketChart q *ᵥ v := by
  have ha := r.site_band p
  obtain ⟨_,rg⟩ := r.rg
  rw [← r.kin.chart_dif hq v]
  apply difZ_congr_line
  filter_upwards [
    (limZ_line q v).tendsto.eventually (openBand rg hq),
    (limZ_line a.u (mirror a.south v)).tendsto.eventually (openBand rg ha)]
    with t hq' ha'
  have ha'' := Shear.band ha' a.south
  rw [r.site_chart ha']
  rw [Shear.line, twice] at ha'' ⊢
  exact chart_shift rg (Shear.band ha a.south) hq
    ((r.site_chart ha _).symm.trans p.1) ha'' hq'

theorem site_z (a : Site K) :
    mirror a.south a.u 3 =
      sign a.south * (stone h).center Rim.pen a.gate + (L) * (sign a.south * Z a) := by
  change _ = _ + L * (_ * (_ / (L)))
  rw [mirror_three, mul_left_comm (L), mul_div_cancel₀ _ (by chill r.frost []),
    ← mul_add, add_sub_cancel]

theorem site_angle {q a} (hq : q ∈ h.ann.pocketBand) (p : Patch h (h.ann.pocketChart q) a) :
    ∃ i t, Turn t ∧ q 3 - h.ann.a * (h.ann.center i + t) = L * (sign a.south * Z a) := by
  have ha := r.site_band p
  obtain ⟨_,rg⟩ := r.rg
  obtain ⟨t,ht,eq⟩ := turn_of_chart rg hq (Shear.band ha a.south)
    (p.1.symm.trans (r.site_chart ha _))
  obtain ⟨u,hu,ec⟩ := center h a.gate a.south
  refine ⟨index a.gate a.south,u+t,Gulf.Quay.turn_add hu ht,?_⟩
  rw [eq,r.site_z a,ec,← add_assoc,mul_add _ (_ + u),add_sub_add_right_eq_sub,
    add_sub_cancel_left]

theorem angle_site {q} (hq : q ∈ h.ann.pocketBand) (i) {t} (ht : Turn t) :
    ∃ a : Site K, a.u ∈ h.ann.pocketBand ∧ (stone h).point a = h.ann.pocketChart q ∧
      q 3 - h.ann.a * (h.ann.center i + t) = L * (sign a.south * Z a) := by
  obtain ⟨_,rg⟩ := r.rg
  obtain ⟨g,b,rfl⟩ := Shear.onto i
  obtain ⟨u,hu,ec⟩ := center h g b
  obtain ⟨p,hp,e,tY⟩ := chart_of_turn rg hq (Gulf.Quay.turn_add hu (Gulf.Quay.turn_neg ht))
  let a : Site K := ⟨g,b,mirror b p⟩
  have ha : a.u ∈ h.ann.pocketBand := Shear.band hp b
  have hp' : mirror a.south a.u = p := twice b p
  refine ⟨a,ha,?_,?_⟩
  · rw [Rim.Stone.point,r.site_chart ha,hp',e]
  · have ez := r.site_z a
    rw [hp',tY,show sign a.south * (stone h).center Rim.pen a.gate = _ from ec] at ez
    ksolve [ez]

/-! ### Burial at mouths -/

theorem wet_at {q y} (hq : q ∈ h.ann.pocketBand) (e : h.ann.pocketChart q = y)
    (hy : 0 ≤ h.level y) (hy' : h.level y ≤ 3 * tip h)
    {i t} (ht : Turn t) (hm : |q 3 - h.ann.a * (h.ann.center i + t)| ≤ L) :
    Wet h y := by
  obtain ⟨a,ha,ey,ez⟩ := r.angle_site hq i ht
  rw [e] at ey
  have ev := r.site_level ha
  rw [ey] at ev
  refine ⟨a,ey,?_,Or.inl ⟨?_,?_⟩⟩
  · chill r.frost [hy,ev]
  · chill! r.frost [hy',ev]
  · rw [ez,abs_mul,abs_of_pos (show 0 < L by chill r.frost []),
      abs_mul,abs_sign,one_mul] at hm
    chill r.frost [hm]

/-- Shallow point close to a view near the end of a leg
is in the cap region. -/
theorem wet [GenericTheory] {y} {v : View}
    (hy : 0 ≤ h.level y) (hy' : h.level y ≤ 3 * tip h)
    (hx : |v.x| ≤ 3 * tip h) (lo : 0 ≤ v.margin h.ann) (hi : v.margin h.ann ≤ 4 * gap h)
    (near : size (y - v.cart h.ann) ≤ h.d ^ s 623) : Wet h y := by
  obtain ⟨i,t,ht,htm⟩ := r.nearest lo
  obtain ⟨q,hq,eq,fee⟩ := r.kin.lift (show |v.x| ≤ _ by chill! r.frost [hx])
    (near.trans (by chill r.frost []))
  have : |q 3 - v.Y| ≤ h.d ^ s 622 := by
    change |(q - v.q) 3| ≤ _
    rw [← Cart.size_k]
    refine (size_apply_le _ _).trans (fee.trans ?_)
    change size (y - v.cart h.ann) / _ ≤ _
    chill r.frost [near]
  exact r.wet_at hq eq hy hy' (i := i) ht (by chill! r.frost [this,htm,hi])

/-! ### Testing toward decreasing depth -/

variable [GenericTheory]

theorem trial {x} (hx : |h.level x| ≤ h.d ^ s 602) :
    ∃ τ, size τ ≤ 1 ∧ Kernel h x τ ∧ difZ h.level x τ = -(h.d ^ s 604) := by
  obtain ⟨q,hq,rfl⟩ := r.kin.onto hx
  let v : K4 := Pi.single 2 (-(h.d ^ s 604))
  have e : v 2 = -(h.d ^ s 604) := Pi.single_eq_same ..
  have f : size v = h.d ^ s 604 := by
    rw [size_single,Cart.size_k,abs_neg,abs_of_pos (by chill r.frost [])]
  refine ⟨_,?_,?_,(r.kin.level_dif hq v).trans e⟩
  · chill! +size r.frost [r.kin.jac_size hq,f]
  · intro a p _ _
    refine ⟨mirror a.south v, ?_, (mirror_small _ _).trans (by chill r.frost [f]),
      Or.inl ?_⟩
    · rw [r.site_vector hq p,sub_self,Cart.size_zero]
      chill r.frost []
    · rw [mirror_two,e]
      chill r.frost []

/-! ### Motion -/

/-- Heading away from hinge. -/
def Outward (h : Hall K) (v : View) (c : K) : Prop :=
  (0 < c ∧ h.ann.a * v.leg.hinge - gap h ≤ v.Y) ∨
    (c < 0 ∧ v.Y ≤ h.ann.a * v.leg.hinge + gap h)

omit [GenericTheory] in
/-- A scaled mouth offset means we're near one end; if heading
outward we head toward that end. -/
theorem mouth_crossing {v : View} (lo : 0 ≤ v.margin h.ann)
    (i) {t} (ht : Turn t)
    {z} (low : 0.7 ≤ |z|) (hi : |z| ≤ 3)
    (offset : |v.Y - h.ann.a * (h.ann.center i + t) - L * z| ≤ gap h)
    {c} (outw : Outward h v c) :
    z * c < 0 := by
  unfold View.margin at lo
  unfold Outward at outw
  rw [mul_neg_iff]
  chill! r.frost [lo,low,hi,offset,outw,r.door,
    r.quarter.hinge_clearY v.leg, r.quarter.center_clearY v.leg i ht]

theorem motion {v : View} (hv : v.Span h)
    {x} (place : size (x - v.cart h.ann) ≤ h.d ^ s 624)
    {u} (nu : size u ≤ (h.d ^ s 605)⁻¹) (vert : u 2 = 0)
    (lat : h.d ^ s 605 ≤ |u 3|) (outw : Outward h v (u 3))
    {τ} (err : size (T.Glide.jac h.ann.pocketChart v.q *ᵥ u - τ) ≤ h.d ^ s 623) :
    Kernel h x τ := by
  obtain ⟨q,hq,rfl,fee⟩ := r.kin.lift (show |v.x| ≤ _ by chill! r.frost [hv.1])
    (place.trans (by chill r.frost []))
  have fee : size (q - v.q) ≤ h.d ^ s 623 := by
    refine fee.trans ?_
    change size (_ - v.cart h.ann) / _ ≤ _
    chill r.frost [place]
  intro a p shall hz
  refine ⟨mirror a.south u,?_,(mirror_small _ _).trans nu,Or.inr ⟨shall,?_,?_,?_⟩⟩
  · rw [r.site_vector hq p]
    refine (size_sub_le_size_sub_add_size_sub ..).trans
      ((add_le_add le_rfl err).trans ?_)
    rw [← Matrix.sub_mulVec]
    chill! +size r.frost [r.kin.jac_lip hq (r.band hv.1),fee,nu]
  · rw [mirror_two,vert,abs_zero]
    chill r.frost []
  · rwa [mirror_three,abs_mul,abs_sign,one_mul]
  · obtain ⟨i,t,ht,e⟩ := r.site_angle hq p
    rw [mirror_three,← mul_assoc,mul_comm (Z a)]
    apply r.mouth_crossing hv.2.le i ht _ _ _ outw

    · rwa [abs_mul,abs_sign,one_mul]
    · rw [abs_mul,abs_sign,one_mul]
      exact p.2.2
    · rw [← e,sub_sub_sub_cancel_right,abs_sub_comm]
      change |(q - v.q) 3| ≤ _
      rw [← Cart.size_k]
      exact (size_apply_le _ _).trans (fee.trans (by chill! r.frost []))

end Spray
end

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo Geod ZoomCalc.BigZ Filter
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Zoom]

namespace Showing

/-! ## Differential estimates -/

variable {h : Hall K} {w : D.Dial K} {g : Background K} (r : Showing h w g)
include r

theorem fwd_hol (x) : HolAt (act h g) x := r.cam.hol _
theorem rev_hol (x) : HolAt (reverseMap h g) x := r.cam.rev_hol _

theorem level_lip (x y) :
    |h.level x - h.level y| ≤ size (x-y) / h.d ^ s 601 := r.kin.level_lip ..

theorem level_dif {x} (hx : |h.level x| ≤ h.d ^ s 602) (τ) :
    |difZ h.level x τ| ≤ size τ / h.d ^ s 601 := r.kin.level_dif_size hx τ

theorem back_band {x} (hx : |h.level x| ≤ h.d ^ s 603) :
    |h.level (reverseMap h g x)| ≤ h.d ^ s 602 := by
  change |pen h g x| ≤ _
  chill r.frost [hx, r.pen_shift x]

theorem back_shift {x} (hx : |h.level x| ≤ h.d ^ s 603) [GenericTheory] :
    size (reverseMap h g x - x) ≤ h.d ^ s 626 := by
  have e : size (act h g (reverseMap h g x) - reverseMap h g x) ≤
      h.d ^ s 626 * |h.level (reverseMap h g x)| := r.cam.shift _
  rw [r.act_rd,size_sub_rev] at e
  chill r.frost [e,r.back_band hx]

theorem pen_hol [ArcTheory] {x} (hx : |h.level x| ≤ h.d ^ s 603) :
    HolAt (pen h g) x :=
  (r.kin.level_hol (r.back_band hx)).comp (r.rev_hol x)

section
variable [GenericTheory] [ArcTheory]

theorem fwd_dif (x v) :
    size (difZ (act h g) x v - v) ≤ h.d ^ s 630 * size v := by
  obtain ⟨v',hv,e⟩ : ∃ v', size v' ≤ 1 ∧ size v • v' = v := by
    by_cases t : size v = 0
    · obtain rfl := Cart.size_eq_zero.mp t
      exact ⟨0,Cart.size_zero.trans_le zero_le_one, smul_zero _⟩
    exact ⟨(size v)⁻¹ • v,
      by rw [Cart.size_smul,abs_inv,abs_of_nonneg (Cart.size_nonneg _),inv_mul_cancel₀ t],
      smul_inv_smul₀ t _⟩
  conv_lhs => rw [← e,(r.fwd_hol x).difZ_dir_smul,← smul_sub,Cart.size_smul,
    abs_of_nonneg (Cart.size_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (r.cam.dif _ hv) (Cart.size_nonneg _)

theorem rev_dif (x v) :
    size (difZ (reverseMap h g) x v - v) ≤ h.d ^ s 629 * size v := by
  have e := (r.fwd_hol _).difZ_comp (r.rev_hol x) v
  rw [funext r.act_rd, difZ_id] at e
  have h' := r.fwd_dif (reverseMap h g x) (difZ (reverseMap h g) x v)
  rw [← e,size_sub_rev] at h'
  chill r.frost [h',abs_size_sub_size_le (difZ (reverseMap h g) x v) v,
    Cart.size_nonneg v]

theorem pen_dif {x y τ} (hx : |h.level x| ≤ 3 * tip h)
    (hy : size (y-x) ≤ h.d ^ s 650)
    (ht : size τ ≤ (h.d ^ s 605)⁻¹) :
    |difZ (pen h g) y τ - difZ h.level x τ| ≤ h.d ^ s 620 := by
  have near : |h.level y| ≤ h.d ^ s 603 := by
    chill! r.frost [hx,hy,r.level_lip y x]
  have hb := r.back_band near
  have fee : size (reverseMap h g y - x) ≤ h.d ^ s 625 :=
    (size_sub_le_size_sub_add_size_sub _ y _).trans (by chill r.frost [r.back_shift near,hy])
  have hol : HolAt h.level _ := r.kin.level_hol hb
  unfold pen
  rw [hol.difZ_comp (r.rev_hol y)]
  refine (abs_sub_le _ (difZ h.level (reverseMap h g y) τ) _).trans ?_
  rw [← hol.difZ_dir_sub]
  have hb' : |h.level x| ≤ h.d ^ s 602 := by chill! r.frost [hx]
  refine (add_le_add (r.level_dif hb _) (r.kin.level_dif_lip hb'
    (fee.trans (by chill r.frost [])) τ)).trans ?_
  chill r.frost [fee,r.rev_dif y τ,ht,Cart.size_nonneg τ]

end

end Showing

/-! ## Seeing a slot

If we see the slot somewhere, even in a fairly generous nudge,
then at a point not excused as already acquired by a cap
(and above the collar), we have a simple formula. We
organize this using `Plinth`, a region of actual spacetime that
doesn't use any snapshot-dependent maps (just the sensor).
-/

section
variable (h : Hall K) (w : D.Dial K) (g : Background K) (k : Leg)

def Flag (x : K4) : Prop :=
  ∃ v : View, Moor h w v ∧ v.leg = k ∧ observed h g v = x

def Visible (x : K4) : Prop :=
  -69 ≤ pointsAt h w g k x ∨ Flag h w g k x

def Plinth (x : K4) : Prop :=
  h.d ^ s 630 ≤ h.level x ∧ h.level x ≤ 1.2 * tip h ∧
    4 * gap h ≤ (Cinema.camera.sensor h).edge k x

def cutback (x : K) : K :=
  min 30 (max (-70) ((tip h - x) / w.Δ - 50))

end

namespace Showing

variable {h : Hall K} {w : D.Dial K} {g : Background K} {k : Leg}
variable (r : Showing h w g)
include r

omit r in
theorem points (k x) :
    pointsAt h w g k x = min 30 (max (-70) (min (depth h w (pen h g x))
      ((flap h g k x - gap h) / w.Δ))) := rfl

theorem flag_depth {x} (f : Flag h w g k x) : -6 ≤ depth h w (pen h g x) := by
  obtain ⟨v,m,-,rfl⟩ := f
  rw [(r.read (r.span m.good)).1]
  exact m.depth

theorem seen {x} (hv : Visible h w g k x) :
    0.93 * w.a ≤ h.level x ∧ h.level x ≤ 1.1 * tip h ∧
      0.8 * gap h ≤ flap h g k x := by
  obtain ⟨d,a⟩ : -69 ≤ depth h w (pen h g x) ∧ 0.8 * gap h ≤ flap h g k x := by
    rcases hv with hv|⟨v,m,rfl,rfl⟩
    · rw [points] at hv
      chill! r.frost [hv]
    · obtain ⟨e,a⟩ := r.read (r.span m.good)
      rw [e,a]
      exact ⟨le_trans (by norm_num) m.depth,m.good.2⟩
  chill! r.frost [d,r.pen_shift x,a]

theorem score_high {x} (hx : 0.5 * h.d ^ s 630 ≤ pen h g x)
    (hk : 1.1 * gap h ≤ flap h g k x) :
    pointsAt h w g k x = cutback h w (pen h g x) := by
  rw [points,cutback]
  chill! r.frost [hx,hk]

variable [GenericTheory]

theorem edge {x y} (hy : |h.level y| ≤ h.d ^ s 603)
    (fee : size (y-x) ≤ h.d ^ s 624) (k) :
    |(Cinema.camera.sensor h).edge k x - flap h g k y| ≤ h.d ^ s 620 := by
  rw [abs_sub_comm]
  refine (r.sensor.lip k (reverseMap h g y) x).trans ?_
  chill! r.frost [size_sub_le_size_sub_add_size_sub (reverseMap h g y) y x,
    fee, r.back_shift hy]

theorem plinth {x y} (hx : h.d ^ s 630 ≤ h.level x)
    (nx : ¬Rim.Wet h x) (fee : size (y-x) ≤ h.d ^ s 650)
    (hv : Visible h w g k y) : Plinth h k x := by
  obtain ⟨a,b,c⟩ := r.seen hv
  have hx' : h.level x ≤ 1.2 * tip h := by chill! r.frost [b,fee,r.level_lip y x]
  refine ⟨hx,hx',?_⟩
  have e : 0 < (Cinema.camera.sensor h).edge k x := by
    have hy : |h.level y| ≤ h.d ^ s 603 := by chill! r.frost [a,b]
    chill! r.frost [c,r.edge hy (fee.trans (by chill r.frost [])) k]
  obtain ⟨v,span,rfl,ev⟩ := r.sensor.finds (by chill! r.frost [hx,hx']) e
  rw [← ev, r.sensor.reads span]
  refine le_of_not_gt (fun t => nx (r.wet (by chill r.frost [hx])
    (by chill! r.frost [hx']) (v := v) (by chill! r.frost [span.1]) span.2.le t.le ?_))
  rw [ev,sub_self,Cart.size_zero]
  chill r.frost []

omit [GenericTheory] in
theorem plinth_uniq {x k'} (p : Plinth h k x) (p' : Plinth h k' x) : k = k' := by
  have hx : |h.level x| ≤ 2 * tip h := by chill! r.frost [p.1,p.2.1]
  have b : 0 < 4 * gap h := by chill! r.frost []
  obtain ⟨u,a,rfl,rfl⟩ := r.sensor.finds hx (b.trans_le p.2.2)
  obtain ⟨v,c,rfl,e⟩ := r.sensor.finds hx (b.trans_le p'.2.2)
  exact (r.rules.uniq a c e.symm).1

theorem plinth_near {x y} (p : Plinth h k x) (fee : size (y-x) ≤ h.d ^ s 648) :
    0.9 * h.d ^ s 630 ≤ pen h g y ∧ pen h g y ≤ 1.5 * tip h ∧
      3 * gap h ≤ flap h g k y ∧ |h.level y| ≤ h.d ^ s 603 := by
  have hy : 0.95 * h.d ^ s 630 ≤ h.level y ∧ h.level y ≤ 1.3 * tip h := by
    chill! r.frost [p.1,p.2.1,fee,r.level_lip y x]
  have b : |h.level y| ≤ h.d ^ s 603 := by chill! r.frost [hy]
  have e := r.edge b (fee.trans (by chill r.frost [])) k
  have : 3 * gap h ≤ flap h g k y := by chill! r.frost [p.2.2,e]
  chill! r.frost [hy,r.pen_shift y,this]

theorem plinth_score {x y} (p : Plinth h k x) (fee : size (y-x) ≤ h.d ^ s 648) :
    pointsAt h w g k y = cutback h w (pen h g y) := by
  obtain ⟨a,-,b,-⟩ := r.plinth_near p fee
  exact r.score_high (by chill! r.frost [a]) (by chill! r.frost [b])

theorem plinth_view {x y} (p : Plinth h k x) (fee : size (y-x) ≤ h.d ^ s 648) :
    ∃ v : View, v.Good h ∧ v.leg = k ∧ observed h g v = y ∧
      0.9 * h.d ^ s 630 ≤ v.x ∧ v.x ≤ 1.5 * tip h ∧ 3 * gap h ≤ v.margin h.ann := by
  obtain ⟨a,b,c,-⟩ := r.plinth_near p fee
  obtain ⟨v,span,rfl,rfl⟩ := r.find (k := k) (x := y) (by chill! r.frost [a,b])
    (by chill! r.frost [c])
  rw [(r.read span).1] at a b
  rw [(r.read span).2] at c
  exact ⟨v,⟨span.1,le_trans (by chill! r.frost []) c⟩,rfl,rfl,a,b,c⟩

/-! ## Burial -/

theorem wet {v : View} (span : v.Span h)
    (hx : 0 ≤ h.level (observed h g v))
    (m : v.margin h.ann ≤ 4 * gap h) :
    Rim.Wet h (observed h g v) :=
  r.toSpray.wet hx
    (by chill! r.frost [span.1,r.obs_shift span])
    (by chill! r.frost [span.1]) span.2.le m
    (by chill! r.frost [span.1,r.obs_drift span])

theorem wet_frays {v : View} (span : v.Span h)
    (hx : 0.31 * w.Hdiam ≤ h.level (observed h g v))
    (f : Frays h w v) :
    Rim.Wet h (observed h g v) :=
  r.wet span (by chill r.frost [hx])
    ((r.frays_gap f (by chill r.frost [hx,r.obs_shift span])).trans (by chill! r.frost []))

/-! ## Looking for a leg -/

omit [GenericTheory] in
theorem wrap {x} (hx : |pen h g x| ≤ h.d ^ s 602) :
    ∃ v : View, observed h g v = x ∧ pen h g x = v.x ∧ 0 ≤ v.margin h.ann := by
  obtain ⟨_,rg⟩ := r.rg
  obtain ⟨p,hp,ep⟩ := r.kin.onto hx
  obtain ⟨k,t,ht,l,u⟩ := r.quarter.coverY (p 3)
  obtain ⟨q,hq,e,y⟩ := Shear.chart_of_turn rg hp (Gulf.Quay.turn_neg ht)
  have eq := e.trans ep
  refine ⟨⟨k,q⟩,(congrArg (act h g) eq).trans (r.act_rd x),?_,?_⟩
  · rw [pen,← eq]
    exact r.kin.level_eq hq
  · change 0 ≤ min (q 3 - _) (_ - q 3)
    rw [y,mul_neg,← sub_eq_add_neg]
    exact le_min (sub_nonneg.mpr l) (sub_nonneg.mpr u)

theorem belt {x} (lo : 1.02 * w.a ≤ h.level x) (hi : h.level x ≤ 0.9 * tip h) :
    Rim.Wet h x ∨ ∃ k, 19 ≤ pointsAt h w g k x := by
  have hb : 1.019 * w.a ≤ pen h g x ∧ pen h g x ≤ 0.91 * tip h :=
    by chill! r.frost [lo,hi,r.pen_shift x]
  obtain ⟨v,ev,ex,m⟩ := r.wrap (x := x) (by chill! r.frost [hb])
  rw [ex] at hb
  have hx : |v.x| ≤ 2 * tip h := by chill! r.frost [hb]
  rcases le_total (v.margin h.ann) (4 * gap h) with ht|ht
  · left
    refine r.toSpray.wet (by chill r.frost [lo]) (by chill! r.frost [hi])
      (by chill! r.frost [hx]) m ht ?_
    rw [size_sub_rev,← r.rd v,ev]
    exact (r.back_shift (by chill! r.frost [lo,hi])).trans (by chill r.frost [])
  · right
    refine ⟨v.leg, ?_⟩
    rw [← ev,r.score ⟨hx,by chill! r.frost [ht]⟩]
    chill! r.frost [hb,ht]

end Showing

end Glacier
end

/-!
# Capsule: Contacts of the glider layer

For ADS rgeo. Local verification of exposure, response, pair
tests and earnings for layer A (glider connectors). Also
the belt earning (cap or glider layer). We don't include
certifying the required lamp walks here, but set up a general
walk class `Skates` for this purpose, and for motion arguments
in the sleeve.

Around unreleased contacts where the glider layer factors today
or tomorrow, we can ignore its angular clipping in the score:
we're far from the ends if not buried by the cap layer. We're
also far from its inner clip near the collar. Thus we can use
the depth read in the glider view, with test vector oriented toward
decreasing level. We can in fact use the same depth out to a
large nudge. This also makes the wafer claim for trajectories
quite simple, since they preserve view depth.

The capwards test vectors can also include velocities of
glider trajectories in the outward direction (see `Shear`).

-/

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo

open Geod Zinc ZoomCalc.BigZ Filter
open Room (Pin)
open ZoomCalc.Cart (size)

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-! ## Plan -/

section
variable [Zoom]

/-- Walks in one snapshot. -/
structure Skates (h : Hall K) (d : D.Dial K) (g : Background K) (k : Leg) (w : Walk) : Prop where
  regular : LiftsOn w.run w.span
  hol {t} : t ∈ w.span → HolAt w.run t
  flag {t} : t ∈ w.span → w.swing → Flag h d g k (w.run t)
  visible {t} : t ∈ w.span → Visible h d g k (w.run t)
  level : ∃ X, ∀ t ∈ w.span, pen h g (w.run t) = X
  direction {t} : t ∈ w.span → Kernel h (w.run t) (w.velocity t)

variable (c : Coupon)

abbrev dial (d) := (c.day d).slip.dial
abbrev bg (d) := (c.day d).nom
def plummet (d : Bool) (x : Pin) : K := pen c.y.hall (bg c d x.1) x.2
def charge (d : Bool) (k : Leg) (x : Pin) : K :=
  pointsAt c.y.hall (dial c d) (bg c d x.1) k x.2

def wave (k : Leg) (d : Bool) (x : Pin) : Prop :=
  Flag c.y.hall (dial c d) (bg c d x.1) k x.2

def answer (q : Query) : Reply where
  D d x := tip c.y.hall - plummet c d x
  E d _ := (dial c d).Δ
  test := Kernel c.y.hall q.x.2
  tag := none

def tactics (k : Leg) : Plan where
  solid _ := False
  flag := wave c k
  reply := answer c
  onFoot w := Skates c.y.hall (dial c w.day) (bg c w.day w.v) k w

end

@[instance_reducible] def glacial : FlyIron where
  plan c i := tactics c (Leg.get i)

class Flux [Iron] : Prop where
  tactics [Zoom] (c i) : Iron.get c ⟨.fly,i⟩ = tactics c (Leg.get i)

theorem flux [Iron] [RimIron] [ArcIron] [BridgeIron] [MateIron] [WallIron] [PoleIron]
    [@IronCast _ _ _ _ glacial _ _ _ _ _ _] : Flux where
  tactics c i := by
    let := glacial
    exact IronCast.fly c i

end Glacier
end

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo Zinc Geod ZoomCalc.BigZ Filter
open Room (Pin)
open ZoomCalc.Cart (size)

/-! ## Tokens -/

/-- Slot as a token. -/
def mark (k : Leg) : Token := ⟨.fly,k.num⟩

variable [Request] [Design] [Forecast] [Block]

section
variable [PiecerAll] [Show] [Fit]

theorem slots :
    (Piecer.piece .fly).slots = Finset.range 4 := by rw [Fit.eq,Show.slots]

theorem valid (k : Leg) : (mark k).Valid := by
  change _ ∈ (Piecer.piece .fly).slots
  rw [slots,Finset.mem_range]
  cases k <;> decide

theorem flight {X : Token} (rx : X.role = .fly) (vx : X.Valid) : ∃ k, X = mark k := by
  rcases X with ⟨r,i⟩
  change r = _ at rx
  subst r
  change i ∈ (Piecer.piece .fly).slots at vx
  rw [slots,Finset.mem_range] at vx
  exact ⟨Leg.get i,by rw [mark,Leg.num_get vx]⟩

end

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Zoom]

namespace Flux
variable [Iron] [Flux]

theorem plan (c k) : Iron.get c (mark k) = Glacier.tactics c k := by
  rw [mark,Flux.tactics,Leg.get_num]

theorem flag (c k) :
    (Iron.get c (mark k)).flag = wave c k := by
  rw [plan]; rfl

theorem solid {c k q} :
    ¬(Iron.get c (mark k)).solid q := by
  rw [plan]; exact id

theorem step (c k w) :
    (Iron.get c (mark k)).onFoot w ↔
      Skates c.y.hall (dial c w.day) (bg c w.day w.v) k w := by
  rw [plan]; rfl

theorem reply (c k) : Zinc.reply c (mark k) = answer c := by
  rw [Zinc.reply,plan]; rfl

end Flux

/-! ## Playing over a changeover -/

variable [PiecerAll]

structure Travel (c : Coupon) : Prop where
  day (d) : Screen c.y.hall (c.day d)
  joint (d) (x : Pin) : HolAt (fun x : Pin => reverseMap c.y.hall (bg c d x.1) x.2) x
  drift (x) : High 0 ((plummet c true x - plummet c false x) / (dial c false).Δ)
  shrink : c.pair → High 0 ((dial c true).Δ / (dial c false).Δ)
  solo : c.pair = false → c.day true = c.day false

namespace Travel

variable {c : Coupon} (r : Travel c)
include r

theorem view (d v) : Showing c.y.hall (dial c d) (bg c d v) :=
  (r.day d).view v

theorem spray (d) : Spray c.y.hall (dial c d) :=
  (r.day d).toSpray

theorem frost (d) : Chill c.y.hall.d (Chill.flakes (dial c d)) :=
  (r.spray d).frost

theorem slot (k d v) : Zinc.sleeve c (mark k) d v =
    let f := pointsAt c.y.hall (dial c d) (bg c d v) k
    ⟨fun _ => f, f, fun _ => .blank⟩ := by
  have h := (r.day d).seats.formula v k.num
  rw [(r.day d).hall,Leg.get_num] at h
  exact h

theorem value (k d w) : Zinc.value c (mark k) d w = charge c d k := by
  funext x
  rw [Zinc.value,r.slot]
  rfl

theorem value_lifts (k d w) : Lifts (Zinc.value c (mark k) d w) := by
  rw [r.value]
  have h := (r.day d).seats.lifts k
  rw [(r.day d).hall] at h
  exact h

theorem value_mem (k d w x) : Zinc.value c (mark k) d w x ∈ Set.Icc (-70) 30 := by
  rw [r.value]
  exact ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩

theorem blank (k d v pan) : (Zinc.sleeve c (mark k) d v).panel pan = .blank := by
  rw [r.slot]

theorem plummet_lifts (d) : Lifts (plummet c d) :=
  (r.spray d).kin.level_lifts.comp (r.day d).lifts (fun _ _ => Set.mem_univ _)

theorem flag_margin {k q d x} (f : wave c k d x) :
    42 * (answer c q).E d x ≤ (answer c q).D d x := by
  have h : -6 ≤ Fly.depth c.y.hall (dial c d) (plummet c d x) :=
    (r.view d x.1).flag_depth f
  change 42 * (dial c d).Δ ≤ tip c.y.hall - plummet c d x
  chill! (r.frost d) [h]

/-! ### Wafer -/

theorem drift' (d x) :
    High 0 ((plummet c d x - plummet c false x) / (dial c false).Δ) := by
  cases d
  · rw [sub_self,zero_div]; exact .zero
  · exact r.drift x

theorem cut_drift (d x) :
    High 0 (cutback c.y.hall (dial c false) (plummet c false x) -
      cutback c.y.hall (dial c false) (plummet c d x)) := by
  have h : High 0 (((tip c.y.hall - plummet c false x) / (dial c false).Δ - 50) -
      ((tip c.y.hall - plummet c d x) / (dial c false).Δ - 50)) := by
    rw [sub_sub_sub_cancel_right,← sub_div,sub_sub_sub_cancel_left]
    exact r.drift' ..
  unfold cutback
  refine h.of_abs_le ?_
  ksolve []

variable [GenericTheory]

theorem scored {k x} (p : Plinth c.y.hall k x) (d w)
    {y : Pin} (fee : size (y.2-x) ≤ c.y.hall.d ^ s 648) :
    Zinc.value c (mark k) d w y = cutback c.y.hall (dial c d) (plummet c d y) := by
  rw [r.value]

  exact (r.view d y.1).plinth_score p fee

theorem wafer {k} {x : Pin} (p : Plinth c.y.hall k x.2) (d w) :
    High 0 (Zinc.value c (mark k) false w x -
      cutback c.y.hall (dial c false) (plummet c d x)) := by
  rw [r.scored p _ _ (by rw [sub_self,Cart.size_zero]; chill (r.frost d) [])]
  exact r.cut_drift d x

/-! ### Differentiating -/

variable [ArcTheory]

omit [GenericTheory] in
theorem plummet_hol (d) {x : Pin} (hx : |c.y.hall.level x.2| ≤ c.y.hall.d ^ s 603) :
    HolAt (plummet c d) x :=
  HolAt.comp (f := fun x : Pin => reverseMap c.y.hall (bg c d x.1) x.2) (x := x)
    ((r.spray d).kin.level_hol ((r.view d x.1).back_band hx)) (r.joint d x)

omit [GenericTheory] in
theorem slope (q d α) {x : Pin} (hx : |c.y.hall.level x.2| ≤ c.y.hall.d ^ s 603) (τ) :
    (answer c q).slope d α x τ = -difZ (pen c.y.hall (bg c d x.1)) x.2 τ := by
  have pen_dif : HasDifZ (plummet c d) x (0,τ)
      (difZ (pen c.y.hall (bg c d x.1)) x.2 τ) := by
    refine (((r.view d x.1).pen_hol hx).hasDifZ τ).congr_line
      (Eventually.of_forall (fun t => ?_))
    change _ = pen c.y.hall (bg c d (x.1 + t • 0)) (x.2 + t • τ)
    rw [smul_zero,add_zero]
  change difZ (fun y => tip c.y.hall - plummet c d y - α * (dial c d).Δ) x (0,τ) = _
  apply HasDifZ.difZ
  rw [← sub_zero (-_), ← zero_sub]
  exact ((HasDifZ.const _).sub pen_dif).sub (HasDifZ.const _)

variable {q : Query}

theorem slope_err (hq : |c.y.hall.level q.x.2| ≤ 3 * tip c.y.hall)
    {y} (hy : y ∈ box c.y.hall q) {τ} (ht : size τ ≤ (c.y.hall.d ^ s 605)⁻¹) (d α) :
    |(answer c q).slope d α y τ + difZ c.y.hall.level q.x.2 τ| ≤ c.y.hall.d ^ s 620 := by
  have a := r.view d y.1
  have b : |c.y.hall.level y.2| ≤ c.y.hall.d ^ s 603 := by
    chill! (r.frost d) [hq,hy.2,a.level_lip y.2 q.x.2]
  rw [r.slope _ _ _ b,neg_add_eq_sub,abs_sub_comm]
  exact a.pen_dif hq hy.2 ht

theorem slope_bite (hq : |c.y.hall.level q.x.2| ≤ 3 * tip c.y.hall)
    {τ} (ht : size τ ≤ (c.y.hall.d ^ s 605)⁻¹)
    (hz : difZ c.y.hall.level q.x.2 τ ≤ -(c.y.hall.d ^ s 612))
    {y} (hy : y ∈ box c.y.hall q) (d α) :
    bite c.y.hall ≤ (answer c q).slope d α y τ := by
  unfold bite
  chill (r.frost d) [r.slope_err hq hy ht d α,hz]

theorem corner (hq : |c.y.hall.level q.x.2| ≤ 3 * tip c.y.hall) :
    CurrentCorner c.y.hall q (answer c q) := by
  have hx : |c.y.hall.level q.x.2| ≤ c.y.hall.d ^ s 602 := by
    chill! (r.frost false) [hq]
  have bound : 1 ≤ (c.y.hall.d ^ s 605)⁻¹ := by chill (r.frost false) []
  constructor
  · intro d α y τ _ hy ht
    unfold bite
    chill (r.frost d) [r.slope_err hq hy (ht.trans bound) d α,ht,(r.view d 0).level_dif hx τ]
  · obtain ⟨τ,ht,k,e⟩ := (r.spray false).trial hx
    exact ⟨τ,k,ht,fun d α _ _ hy =>
      r.slope_bite hq (ht.trans bound) (by chill (r.frost d) [e]) hy d α⟩

/-! ### Exposure -/

omit [ArcTheory] in
theorem short {q : Query} (hq : q.high = false) {y} (hy : y ∈ nudge c.y.hall q) :
    size (y.2 - q.x.2) ≤ c.y.hall.d ^ s 650 := by
  rcases hy with rfl|⟨-,h⟩|⟨t,-⟩
  · rw [sub_self,Cart.size_zero]; chill (r.frost false) []
  · exact h
  · simp [hq] at t

theorem current [Grain] [Peaks] {k} (hq : q.high = false)
    (p : Plinth c.y.hall k q.x.2) :
    Current c (mark k) q (answer c q) where
  pos d _ _ := by
    change 0 < (dial c d).Δ
    chill (r.frost d) []
  value d w {y} _ hy := by
    have b : 0 < c.y.hall.d ^ s 650 := by chill (r.frost d) []
    obtain ⟨u,low⟩ := exists_low b.ne'
    filter_upwards [eventually_high_nhdsZ u] with x hx
    have hz : |size (x.2 - y.2)| < _ :=
      (Cart.high_size.mpr (high_prod_iff.mp hx).2).abs_lt low
    rw [r.scored p _ _ ((size_sub_le_size_sub_add_size_sub _ y.2 _).trans
      (by chill (r.frost d) [hz,r.short hq hy]))]
    cases w <;> rfl
  depth_lift d := ((LiftsOn.const _).sub (r.plummet_lifts d)).mono (Set.subset_univ _)
  retreat_lift _ := LiftsOn.const _
  depth d _ hy := (HolAt.const _).sub (r.plummet_hol d
    ((r.view d 0).plinth_near p ((r.short hq hy).trans (by chill (r.frost d) []))).2.2.2)
  retreat _ _ _ := HolAt.const _
  shrink g _ := r.shrink g
  drift {y} _ _ := by
    change High 0 (((_ - plummet c true y) - (_ - plummet c false y)) / _)
    rw [sub_sub_sub_cancel_left,← neg_sub,neg_div]
    exact (r.drift y).neg
  solo g := by
    simp only [answer,dial,plummet,bg,r.solo g,true_and]

end Travel
end Glacier
end

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo Zinc Geod ZoomCalc.BigZ Filter
open Room (Pin)
open ZoomCalc.Cart (size)

/-! ## Excluding the summit and pole -/

section
variable [Zoom] [Grain]

theorem p_size : 0 < p ∧ p ≤ 0.001 := by
  constructor
  · exact (map_zero K.real).symm.trans_lt (K.real_strictMono Grain.pos)
  · have := K.real_strictMono.monotone (Grain.tiny.trans (show _ ≤ 1 / 1000 by norm_num))
    rw [map_div₀,map_one,map_ofNat] at this
    exact this.trans (by norm_num)

theorem ep_small : ep ≤ 0.001 := by
  refine le_trans ?_ p_size.2
  apply K.real_strictMono.monotone
  have a : Grain.p ≤ 1 := Grain.tiny.trans (by norm_num)
  exact mul_le_of_le_one_left Grain.pos.le (Real.sqrt_le_one.mpr a)

variable [Peaks]

theorem peak_lo (x : K4) : 0.11 ≤ peak x := by
  refine le_trans ?_ (le_max_right ..)
  have e := K.real_strictMono.monotone (show 11 / 100 ≤ 0.116 + 0.46 * Grain.ep by
    linarith only [Grain.ep_pos])
  rw [map_div₀,map_ofNat,map_ofNat] at e
  exact le_trans (by norm_num) e

theorem cut_lo (x : K4) : 0.1 ≤ Zinc.cut x := by
  have blend (y : K) :
      let z := max 0 (min 1 y)
      0.1 ≤ (0.116 - 0.32 * ep) * (1-z) + (peak x - p^30) * z := by
    have a : p^30 ≤ p := by
      exact pow_le_of_le_one p_size.1.le (p_size.2.trans (by norm_num)) (by decide)
    dsimp only
    let z := max 0 (min 1 y)
    rw [show (0.1 : K) = 0.1 * (1-z) + 0.1 * z by ring]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) (mul_le_mul_of_nonneg_right ?_ ?_)
    · ksolve [ep_small]
    · exact sub_nonneg.mpr (max_le zero_le_one (min_le_left ..))
    · ksolve [peak_lo x,p_size.2,a]
    · exact le_max_left ..
  exact blend _

omit [Peaks] in
theorem nonpolar {x : K4} (hx : |x 3| ≤ 0.2) : ¬Zinc.polar x := by
  rintro ⟨hr,h⟩
  have hn : |Room.Zones.ray x 3| ≤ 0.1 := by
    change |(Hall.radius x)⁻¹ * x 3| ≤ _
    ksolve [hx,hr]
  unfold Zinc.u at h
  have hd : 0 ≤ 1 - (Room.Zones.ray x 3)^2 := by ksolve [hn]
  have sq := K.sq_sqrt hd
  have he := (div_le_iff₀ p_size.1).mp h
  ksolve [hn,sq,he,p_size,K.sqrt_nonneg (1 - (Room.Zones.ray x 3)^2)]

end

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Zoom] [PiecerAll] [Grain] [Peaks]

namespace Travel
variable {c : Coupon} (r : Travel c)
include r

/-- Well down near the glider belt. This also records
some location information for other layers. -/
def AtFoot (h : Hall K) (x : K4) : Prop :=
  |h.R x - 0.005| ≤ 0.001 ∧ |x 3| ≤ 0.2

omit [Grain] [Peaks] in
theorem bottom {x : K4} (hx : c.y.hall.level x ≤ 2 * c.y.hall.d ^ s 603) :
    AtFoot c.y.hall x ∧ c.y.hall.off x ≤ -1 := by
  obtain ⟨a,b,c⟩ := (r.spray false).region hx
  exact ⟨⟨a.trans (by norm_num), b.trans (by norm_num)⟩, c⟩

theorem settled {x : K4} (hx : c.y.hall.level x ≤ 3 * tip c.y.hall)
    (X) : Settled c.y.hall X x := by
  obtain ⟨⟨a,-⟩,b⟩ := r.bottom (x := x) (by chill! (r.frost false) [hx])
  refine ⟨⟨?_,?_⟩,b.trans (by norm_num),fun _ => ?_,fun _ => ?_⟩
  · ksolve [a]
  · ksolve [a]
  · chill (r.frost false) [a,peak_lo x]
  · ksolve [a]

theorem low {q} (d : Domain c q) (a : AtFoot c.y.hall q.x.2) : q.high = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases d.high h with ⟨-,w⟩|⟨-,p⟩
  · unfold crown gamma at w
    chill (r.frost false) [a.1,w,cut_lo q.x.2]
  · exact nonpolar a.2 p

/-- In particular the early hail test for this layer is clear. -/
theorem hail [Show] [Fit] [Iron] [Flux] : Wallet.EarlyHail c .fly := by
  intro X rx vx
  obtain ⟨k,rfl⟩ := flight rx vx
  have low (x : Pin) (w : Wallet.Wet c (mark k) x) :
      c.y.hall.level x.2 ≤ 2 * c.y.hall.d ^ s 603 := by
    obtain ⟨d,h⟩ := w
    rw [Flux.flag,r.value] at h
    have lo := ((r.view d x.1).seen (k := k) (x := x.2)
      (h.symm.imp_left (le_trans (by norm_num)))).2.1
    chill! (r.frost false) [lo]
  constructor
  · intro x h
    apply lt_of_not_ge
    intro e
    exact nonpolar (r.bottom (low x h)).1.2
      ⟨((r.day false).radius (low x h)).trans (by norm_num), e.trans (by norm_num)⟩
  · intro x h
    chill (r.frost false) [(r.bottom (low x h)).1.1,peak_lo x.2]

variable [GenericTheory]

theorem low_nudge {q} (d : Domain c q) {y} (hy : y ∈ nudge c.y.hall q)
    (f : c.y.hall.level y.2 ≤ 3 * tip c.y.hall) :
    q.high = false := by
  apply r.low d
  rcases hy with rfl|⟨-,fee⟩|⟨-,m,n⟩
  · exact (r.bottom (by chill! (r.frost false) [f])).1
  · exact (r.bottom (by chill! (r.frost false) [f,fee,(r.view false 0).level_lip y.2 q.x.2])).1
  · have b : |y.2 3 - q.x.2 3| ≤ c.y.hall.d ^ s 255 := by
      rw [← Cart.size_k]
      exact (size_apply_le (Hall.spatialPart (y.2 - q.x.2)) 2).trans m
    obtain ⟨h,k,-⟩ := (r.spray false).region (x := y.2) (by chill! (r.frost false) [f])
    unfold AtFoot
    chill (r.frost false) [h,k,n,b]

end Travel

/-! ## Cap partner -/

variable [Iron]

/-- Climate facts for the pair of layers on an era coupon. -/
structure Winter (c : Coupon) : Prop extends Travel c where
  rim : Rim.Spray c

namespace Winter

variable {c : Coupon} (w : Winter c)
include w

theorem dry {q} (a : Anchor c q) (hq : far c.y.hall q.x.2) : ¬Rim.Wet c.y.hall q.x.2 := by
  intro wet
  have e : 0.6 * (dial c false).Hdiam ≤ c.y.hall.level q.x.2 := by
    unfold far at hq
    chill (w.frost false) [hq]
  obtain ⟨X,r,v,-,solid⟩ := w.rim.wet false q.x wet e
  exact a.void v (by rw [Token.rank,r]; exact a.rank.1) (solid q rfl)

theorem burial {d} {x : Pin} (hx : 0.6 * (dial c d).Hdiam ≤ c.y.hall.level x.2)
    (wet : Rim.Wet c.y.hall x.2) (wide) :
    ∃ X : Token, X.Valid ∧ X.rank = 3 ∧ 19 ≤ value c X d wide x := by
  obtain ⟨X,r,v,s,-⟩ := w.rim.wet d x wet hx
  exact ⟨X,v,by rw [Token.rank,r]; rfl,s wide⟩

variable [GenericTheory]

theorem belt_at [Show] [Fit] {d} {x : Pin}
    (lo : 0.6 * (dial c d).Hdiam ≤ c.y.hall.level x.2)
    (hi : c.y.hall.level x.2 ≤ 0.9 * tip c.y.hall) (wide) :
    ∃ X : Token, X.Valid ∧ 19 ≤ value c X d wide x ∧ X.rank ≤ 4 := by
  rcases (w.view d x.1).belt (by chill (w.frost d) [lo]) hi with wet|⟨k,v⟩
  · obtain ⟨X,a,b,h⟩ := w.burial lo wet wide
    exact ⟨X,a,h, b.trans_le (by decide)⟩
  · exact ⟨mark k,valid k,by rw [w.value]; exact v, le_rfl⟩

theorem belt [Show] [Fit] : Zinc.Belt c :=
  fun d wide _ hx => w.belt_at (by chill (w.frost d) [hx.1])
    (by chill! (w.frost d) [hx.2]) wide

/-! ### Exposed poses -/

theorem contact {q y k d} (a : Anchor c q) (hq : far c.y.hall q.x.2)
    (hy : y ∈ nudge c.y.hall q)
    (v : Visible c.y.hall (dial c d) (bg c d y.1) k y.2) :
    q.high = false ∧ Plinth c.y.hall k q.x.2 := by
  have g := w.view d y.1
  have l := w.low_nudge a.toDomain hy
    (by chill! (w.frost d) [(g.seen v).2.1])
  exact ⟨l,g.plinth hq (w.dry a hq) (w.short l hy) v⟩

omit [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] w [GenericTheory] in
theorem far4 {q} (a : Anchor c q) (rank : 4 ≤ q.rank) : far c.y.hall q.x.2 :=
  a.far.resolve_right (by rintro ⟨e,-⟩; omega)

variable [Flux]

theorem exposed {q k} (due : Due c q (mark k)) :
    q.high = false ∧ Plinth c.y.hall k q.x.2 := by
  have hq := far4 due.anchor due.rank
  obtain ⟨y,hy,d,v|eye|f⟩ := due.scan
  · obtain ⟨wide,-,v⟩ := v
    rw [w.value] at v
    exact w.contact (d := d) due.anchor hq hy (.inl v)
  · obtain ⟨-,pan,g⟩ := eye
    rw [w.blank] at g
    change 0.3 ≤ (0 : K) at g
    norm_num at g
  · rw [Flux.flag] at f
    exact w.contact (d := d) due.anchor hq hy (.inr f)

theorem region {q k} (due : Due c q (mark k)) : |c.y.hall.level q.x.2| ≤ 3 * tip c.y.hall := by
  have p := (w.exposed due).2
  chill! (w.frost false) [p.1,p.2.1]

theorem locale [Show] [Fit] : Zinc.Local c .fly where
  due rx due := by
    obtain ⟨_,rfl⟩ := flight rx due.valid
    change _ ≤ 2 * tip c.y.hall
    chill! (w.frost false) [(w.exposed due).2.2.1]
  score {X d x} rx vx s := by
    obtain ⟨k,rfl⟩ := flight rx vx
    rw [w.value] at s
    have v : Visible c.y.hall (dial c d) (bg c d x.1) k x.2 :=
      .inl (le_trans (by norm_num) s)
    change _ ≤ 2 * tip c.y.hall
    chill! (w.frost d) [((w.view d x.1).seen v).2.1]

/-! ### Tests on own slot -/

omit [GenericTheory] in
theorem scan_of_skates {k walk q t}
    (s : Skates c.y.hall (dial c walk.day) (bg c walk.day walk.v) k walk)
    (o : On c (mark k) walk q t) :
    Scan c (mark k) (Iron.get c (mark k)).flag q := by
  refine ⟨walk.trace t, .inl o.pos.symm, walk.day, ?_⟩
  rcases s.visible o.time with v|f
  · exact .inl ⟨false,by simp,by rw [w.value]; exact v⟩
  · rw [Flux.flag]
    exact .inr (.inr f)

theorem walks {k walk} (step : Step c (mark k) walk) :
    Walks c (mark k) walk := by
  have s := (Flux.step ..).mp step.onFoot
  refine {
    regular := s.regular
    hol := fun h => s.hol h
    flag := fun swing ht => by rw [Flux.flag]; exact s.flag ht swing
    scan := fun o => w.scan_of_skates s o
    tangent := ?_
    wafer := ?_
  }
  · intro q t o
    refine ⟨1, zero_lt_one, fun _ => rfl, ?_⟩
    rw [one_smul,Flux.reply]
    change Kernel c.y.hall q.x.2 (walk.velocity t)
    rw [o.pos]
    exact s.direction o.time
  · obtain ⟨X,h⟩ := s.level
    refine ⟨cutback c.y.hall (dial c false) X, ?_⟩
    intro q t o
    have due : Due c q (mark k) :=
      ⟨step.valid,o.rank,o.anchor,w.scan_of_skates s o⟩
    have e : plummet c walk.day q.x = X := by rw [o.pos]; exact h t o.time
    rw [← e]
    exact w.wafer (w.exposed due).2 _ _

theorem earns [ArcTheory] (k) : Earns c (mark k) where
  value_lifts := w.value_lifts k
  value_mem := w.value_mem k
  solid _ _ s := False.elim (Flux.solid s)
  current due := by
    rw [Flux.reply]
    exact w.current (w.exposed due).1 (w.exposed due).2
  corner due _ := by rw [Flux.reply]; exact w.corner (w.region due)

  high due hi := by simp [(w.exposed due).1] at hi
  flag _ _ f := by
    rw [Flux.flag] at f
    rw [Flux.reply]
    exact w.flag_margin f
  walk s := w.walks s

omit [GenericTheory] in
theorem located (k) : Located c (mark k) := by
  intro d wide x hx
  rw [w.value,Flux.flag] at hx
  have v : Visible c.y.hall (dial c d) (bg c d x.1) k x.2 :=
    hx.imp_left (le_trans (by norm_num))
  exact w.settled (by chill! (w.frost d) [((w.view d x.1).seen v).2.1]) _

/-! ### Pairs -/

section
omit [Flux]

theorem boxed (q : Query) : q.x ∈ box c.y.hall q := by
  refine ⟨rfl,?_⟩
  rw [sub_self]
  exact Cart.size_zero.trans_le (by chill (w.frost false) [])

omit [GenericTheory] in
theorem bite_pos : 0 < bite c.y.hall := by
  unfold bite
  chill (w.frost false) []

theorem cross_short {q : Query} (lo : q.high = false) {X Y} {r t : Reply}
    (h : ∀ d, ∀ ⦃α τ y⦄, τ ∈ r.test → α ∈ heights → y ∈ box c.y.hall q →
      bite c.y.hall ≤ t.slope d α y τ) :
    Cross c.y.hall q X Y r t where
  strict d _ _ _ ht ha := w.bite_pos.trans_le (h d ht ha (w.boxed q))
  high d _ _ hi := by simp [lo] at hi
  corner d _ _ _ _ ht ha hy := h d ht ha hy
  distinct hi := by simp [lo] at hi

omit [GenericTheory]
variable {Y : Token} {q : Query}

theorem patch (ry : Y.role = .rim) (dy : Due c q Y)
    (hx : c.y.hall.level q.x.2 ≤ 3 * tip c.y.hall) :
    ∃ a, Rim.Patch c.y.hall q.x.2 a ∧ (Rim.stone c.y.hall).v a ≤ 0.1 := by
  obtain ⟨a,e,⟨l,r⟩,z⟩ := (w.rim.response ry dy).site
  have p : Rim.Patch c.y.hall q.x.2 a := ⟨e, by ksolve [l,r], z.trans (by norm_num)⟩
  exact ⟨_,p,(w.spray false).shallow p hx⟩

theorem into (ry : Y.role = .rim) (dy : Due c q Y)
    (hx : c.y.hall.level q.x.2 ≤ 3 * tip c.y.hall) {τ} (t : Kernel c.y.hall q.x.2 τ)
    (d) {α y} (ha : α ∈ heights) (hy : y ∈ box c.y.hall q) :
    bite c.y.hall ≤ (reply c Y q).slope d α y τ := by
  obtain ⟨a,p,l⟩ := w.patch ry dy hx
  have r := w.rim.response ry dy
  exact r.positive d p (t a p l (r.shallow p l).1) ha hy

end

theorem pair_glide {k l} (hne : mark k ≠ mark l) : PairTest c (mark k) (mark l) where
  cross dx dy :=
    let e := (w.view false 0).plinth_uniq (w.exposed dx).2 (w.exposed dy).2
    False.elim (hne (congrArg mark e))
  ahead := ahead_of_le_rank le_rfl
  concession := fun h => by cases h

theorem pair_into {k Y} (ry : Y.role = .rim) (earn : Earns c Y) :
    PairTest c (mark k) Y where
  cross dx dy := by
    rw [Flux.reply]
    exact w.cross_short (w.exposed dx).1 (fun d _ _ _ ht ha hy =>
      w.into ry dy (le_of_abs_le (w.region dx)) ht d ha hy)
  ahead := by
    intro _ walk s _ j _ t ht due _
    left
    intro α ha
    have e := (earn.current due).pos false (.inl rfl)
    apply div_pos _ e
    have sk := (Flux.step ..).mp s.onFoot
    have hx := ((w.view walk.day walk.v).seen (sk.visible ht)).2.1
    exact w.bite_pos.trans_le (w.into ry due (hx.trans (by chill! (w.frost false) []))
      (sk.direction ht) false ha (w.boxed _))
  concession := fun h => by cases h

theorem pair_from [ArcTheory] {k Y} (ry : Y.role = .rim) :
    PairTest c Y (mark k) where
  cross dy dx := by
    rw [Flux.reply]
    have hx := w.region dx
    obtain ⟨_,p,l⟩ := w.patch ry dy (le_of_abs_le hx)
    have r := w.rim.response ry dy
    apply w.cross_short (w.exposed dx).1
    intro d α τ y ht _ hy
    obtain ⟨e,f⟩ := (r.shallow p l).2 τ ht
    exact w.slope_bite hx f e hy d α
  ahead := ahead_of_le_rank (by rw [Token.rank,ry]; change (3:ℤ) ≤ 4; decide)
  concession := fun _ h => by cases h

/-- Enough to show that the lamp walks qualify. -/
theorem funds [ArcTheory] [Show] [Fit] (rim : Zinc.Funded c .rim)
    (hop : Hops c .fly) :
    Zinc.Funded c .fly where
  slot rx vx := by obtain ⟨_,rfl⟩ := flight rx vx; exact w.earns _
  located rx vx := by obtain ⟨_,rfl⟩ := flight rx vx; exact w.located _
  pair {X Y} rx le vx vy hne := by
    obtain ⟨_,rfl⟩ := flight rx vx
    have : Y.role = .rim ∨ Y.role = .fly := by
      change (Y.role.rank.val : ℤ) ≤ 4 at le
      revert le
      cases Y.role <;> decide
    rcases this with ry|ry
    · exact ⟨w.pair_into ry (rim.slot ry vy), w.pair_from ry⟩
    · obtain ⟨_,rfl⟩ := flight ry vy
      exact ⟨w.pair_glide hne,w.pair_glide hne.symm⟩
  roof h := by unfold owner at h; split_ifs at h
  hops := hop

end Winter

end Glacier
end

section
namespace Glacier
open ZoomCalc T.Glide Stage Silo Zinc Geod ZoomCalc.BigZ Filter
open Room (Pin)
open ZoomCalc.Cart (size)

/-! ## Supplying from an ensemble -/

variable [Request] [Design] [Forecast]

theorem high_delta [Zoom] (y : Slip) : High 0 y.dial.Δ := by
  change High 0 (mon (y.x * (1 / y.oldPage.v 244.8)))
  exact (ExactPrice.mon _).price.high (by eprice [y.pos])

variable [Block]

theorem day_eq [Zoom] [Desk] [Calendar] (e : Ensemble) (d : Bool) :
    e.coupon.day d = (e.day d).b := by cases d <;> rfl

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [PiecerAll] [Show] [Aperture] [Vista] [Bell] [Rider]
variable [Cellar] [Chock] [T.Bridge.Outlook] [Margin] [RoundTheory] [Province.Trust]
variable [Forecast.Ready] [GenericTheory]

theorem travel [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble}
    (hp : p.OK) (he : e.OK p) : Travel e.coupon where
  day d := by
    rw [day_eq]
    exact he.y.hall.symm ▸ Frost.stage hp (he.day d)
  joint d x := by
    unfold bg
    rw [day_eq]
    exact he.y.hall.symm ▸ Frost.joint hp (he.day d) x
  drift x := by
    change High 0 ((pen e.y.b.hall (e.z.b.nom x.1) x.2 -
      pen e.y.b.hall (e.y.b.nom x.1) x.2) / e.y.b.slip.dial.Δ)
    by_cases g : e.pair
    · rw [he.y.hall]
      have f := Chill.ensemble hp he g
      rw [he.y.hall] at f
      unfold pen
      have a := Frost.across hp he x.1 x.2
      have z := ((Frost.stage hp he.y).view x.1).level_lip
        (reverseMap p.hall (e.y.b.nom x.1) x.2) (reverseMap p.hall (e.z.b.nom x.1) x.2)
      exact (high_delta e.y.b.slip).of_abs_le (by chill f [a,z])

    · rw [← he.solo (by simp [g]),sub_self,zero_div]
      exact .zero
  shrink g := by
    change High 0 (e.z.b.slip.dial.Δ / e.y.b.slip.dial.Δ)
    exact (high_delta e.y.b.slip).of_abs_le (by chill (Chill.ensemble hp he g) [])
  solo g := by
    change e.pair = false at g
    exact congrArg Stagebill.b (he.solo (by simp [g])).symm

variable [Iron] [Grain] [Peaks]

theorem hail [Fit] [Flux] : Wallet.FlyHail where
  hail hp he := (travel hp he).hail

variable [Rim.Ripple]

theorem winter [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble}
    (hp : p.OK) (he : e.OK p) : Winter e.coupon :=
  ⟨travel hp he, Rim.Ripple.spray hp he⟩

theorem belt [Fit] : Zinc.BeltTheory where
  belt hp he := (winter hp he).belt

theorem side [Fit] [Flux] : FlySide where
  position hp he := (winter hp he).locale

end Glacier
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.glacial
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.flux
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.hail
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.belt
  SmoothBranching.ADS.Ext.Relay.Fly.Glacier.side

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
