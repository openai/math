module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Tick
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Putting D rays on tubes

Movement and radial identity, then angular wheel helpers,
then tube and movement laws and reading momentum for clearance.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
attribute [local irreducible] SmoothBranching.ADS.ZoomCalc.HasDifZ -- defeq cost

noncomputable section
open scoped DPrice KArith

/-!
# Radial law and movement

Finish the clock construction in local coordinates. Show that
moving backwards in clock preserves all needed probe widths.
-/

section
namespace Layout

open ZoomCalc Set Pencil RoadRates Tick
open Geo (MeridianTheory Short)

variable [Zoom] [Request] [Design] [Forecast] {c : Chance}

abbrev center (c : Chance) := mon (c.ω * 0.275)
abbrev narrow (c : Chance) := c.ω * 0.135

local notation "δ" => c.dSlope
local notation "X" => center c

omit [Request] [Design] [Forecast] in
theorem segment_price {t : K} (ht : t ∈ Icc 0 1) : Price 0 t :=
  Price.one.of_le ht.1 ht.2

namespace Load
variable (l : Load c)

structure Safe : Prop extends good : l.Good where
  lower : 1 ≤ l.u
  centered : Price c.threshold (l.d.seat 2 - center c)

abbrev depth (z : Plane) := l.d.seat 2 + z.1
abbrev scale (z : Plane) := c.turnPrice (center c) (l.depth z)
abbrev v (z : Plane) := (l.slot z).2
abbrev w (z : Plane) := (l.ticket z).2

def drop (v : K) := l.d.k * v^2/2

theorem depth_eq (z) : l.depth z = l.d.seat 2 + (l.top + l.E z) - l.drop (l.v z) := by
  rw [l.E_top,drop,depth]
  change _ = _ - l.d.k * (l.turn z.2)^2/2
  karith

namespace Safe
variable {l} (h : l.Safe)
include h

theorem k_pos : 0 < l.d.k := by karith [abs_le.mp h.curve]

theorem room : c.Room := h.valid.room

theorem drop_nonneg (v) : 0 ≤ l.drop v :=
  div_nonneg (mul_nonneg h.k_pos.le (sq_nonneg _)) zero_le_two

variable {z} (m : z ∈ l.strip)
include m

theorem depth_price :
    Price (deep c) (l.depth z - (X - l.drop (l.v z))) := by
  rw [l.depth_eq,sub_sub_sub_cancel_right]
  rw [add_sub_right_comm]
  exact (h.centered.mono c.slope_threshold.le).add
    (h.top_price.add ((High.price m.1).mono c.slope_threshold.le))

theorem scale : Scale c (l.scale z) (l.v z) := by
  obtain ⟨s,g⟩ := scale_exists c (l.v z)
  have e (p) (le : p ≤ c.dWidth) :
      p ≤ l.scale z ↔ Price (2*p) (l.drop (l.v z)) := by
    have t := (h.depth_price m).mono (mul_le_mul_of_nonneg_left le zero_le_two)
    rw [Load.scale,c.le_turn_iff,and_iff_right le]
    constructor
    · intro a
      have b := (a.trans (.inr t)).both (.inl (sub_le_self _ (h.drop_nonneg _)))
      rwa [sub_sub_cancel] at b
    · intro a
      exact .inr ((show Price _ (X-(X-l.drop (l.v z))) by rwa [sub_sub_cancel]).sub_trans
        t.sub_symm)
  have a : s ≤ l.scale z := (e _ g.le).mpr (by unfold drop; zprice [g.price,h.k])
  rcases a.eq_or_lt with eq|lt
  · rwa [← eq]
  · have le : l.scale z ≤ c.dWidth := c.turn_le _ _
    have t := (e _ le).mp le_rfl
    have b : Low (2*s) (l.drop (l.v z)) := by
      unfold drop; zprice [h.k,g.low (lt.trans_le le)]
    exact False.elim (lt_irrefl _
      ((t.high (mul_lt_mul_of_pos_left lt zero_lt_two)).abs_lt b))

theorem transverse_v (t : c.Transverse X (l.depth z)) : δ/2 ≤ |l.v z| := by
  by_contra! lt
  have a : Below c.threshold (X + (l.top - l.drop (l.v z))) X := by
    refine Below.trans (.inr ?_) t
    rw [l.depth_eq,← add_sub_assoc,sub_sub_sub_cancel_right,
      ← add_assoc,← sub_sub,add_sub_add_right_eq_sub]
    exact h.centered.sub_symm.sub (High.price m.1)
  have d : 0 < δ := mon_pos _
  have b : X + l.d.k * δ^2/4 ≤ X + (l.top - l.drop (l.v z)) := by
    unfold Launch.top drop
    karith [
      mul_le_mul_of_nonneg_left (sq_le_sq' (by
          have r := le_mul_of_one_le_right d.le h.lower; karith [d,r])
        (le_mul_of_one_le_right d.le h.lower)) h.k_pos.le,
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr (lt.le.trans (le_abs_self _))) h.k_pos.le,
      mul_nonneg h.k_pos.le (sq_nonneg δ)]
  refine Below.low ?_ ?_ c.slope_threshold (a.smaller b)
  · exact le_add_of_nonneg_right (div_nonneg (mul_nonneg h.k_pos.le (sq_nonneg _)) (by norm_num))
  · rw [add_sub_cancel_left]; zprice [h.k]

theorem radial (t : c.Transverse X (l.depth z)) :
    z.1 = l.top - l.drop (l.w z) := by
  have d : l.drop (l.w z) = l.drop (l.v z) - l.E z := W_far h.k m.1 (h.transverse_v m t)
  exact add_left_cancel (a := l.d.seat 2) (by
    change l.depth z = _
    rw [l.depth_eq,d]; karith)

theorem w_zero : l.w z = 0 ↔ l.v z = 0 := by
  rw [w,ticket,W,mul_eq_zero]
  exact or_iff_left (K.sqrt_pos.mpr ((h.scale m).pos h.k m.1)).ne'

theorem turn (e : l.w z = 0) : ¬ c.Transverse X (l.depth z) := by
  intro t
  have a := h.transverse_v m t
  rw [(h.w_zero m).mp e,abs_zero] at a
  exact not_le.mpr (half_pos (mon_pos _)) a

theorem w_v : High c.dWidth (l.w z - l.v z) :=
  ((h.scale m).err h.k m.1).high (h.scale m).gap

theorem scale_w : Scale c (l.scale z) (l.w z) :=
  (h.scale m).move (h.w_v m).price

theorem narrow_w : Price (narrow c) (l.w z) ↔ Price (narrow c) (l.v z) := by
  have e := h.w_v m
  constructor <;> intro t <;> dprice c.y.pos [e,t]

theorem approx :
    Price c.threshold (l.depth z - ((l.d.seat 2 + l.top) - l.drop (l.w z))) := by
  rw [l.depth_eq,sub_sub_sub_comm,add_sub_add_left_eq_sub,add_sub_cancel_left]
  refine (High.price m.1).sub ?_
  have e : Price (c.threshold-l.scale z) (l.w z-l.v z) :=
    (h.scale m).err h.k m.1
  rw [drop,drop,← sub_div,← mul_sub,sq_sub_sq]
  zprice [h.k,e,(h.scale m).price,(h.scale_w m).price]

theorem narrow_depth (e : Price (narrow c) (l.v z)) :
    Price (0.270*c.ω) (l.depth z) := by
  rw [← sub_add_cancel (l.depth z) (X-l.drop (l.v z))]
  refine ((h.depth_price m).mono (by eprice [c.y.pos])).add ?_
  unfold drop
  dprice c.y.pos [h.k,e]

omit m h in
theorem center_bed : c.Bed X :=
  c.bed_zero.step (by rw [sub_zero]; dprice c.y.pos [])

theorem narrow_bed (b : c.Bed (l.depth z)) : Price (narrow c) (l.v z) :=
  (h.scale m).price.mono (Chance.turn_bed center_bed b)

theorem roof : l.depth z < 0.01*c.bedTop := by
  have a : High (c.ω*0.272) (l.depth z+l.drop (l.v z)) := by
    have d := h.depth_price m
    rw [sub_sub_eq_add_sub] at d
    dprice c.y.pos [d]
  have p : 0 < c.bedTop := mon_pos _
  have b := a.abs_lt (show Low _ (0.01*c.bedTop) by ezprice [c.y.pos])
  rw [abs_of_pos (mul_pos (by norm_num) p),abs_lt] at b
  exact (le_add_of_nonneg_right (h.drop_nonneg _)).trans_lt b.2

theorem bed_upper : Fuzzy (l.depth z) c.bedTop :=
  .of_le ((h.roof m).le.trans (mul_le_of_le_one_left (mon_pos _).le (by norm_num)))

end Safe

structure Return (z z' : Plane) : Prop where
  src : z ∈ l.strip
  dst : z' ∈ l.strip
  clock : ∃ t ∈ Icc (0 : K) 1, Price c.threshold (l.w z' - t*l.w z)

namespace Return
variable {l} (h : l.Safe) {z z'} (r : l.Return z z')
include h r

theorem order : Below c.threshold (l.depth z) (l.depth z') := by
  obtain ⟨t,ht,e⟩ := r.clock
  refine Below.trans (.inr (h.approx r.src)) (Below.trans ?_ (.inr (h.approx r.dst).sub_symm))
  have a : l.drop (t*l.w z) ≤ l.drop (l.w z) := by
    unfold drop
    rw [mul_pow]
    gcongr
    · exact h.k_pos.le
    · exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht.1 ht.2)
  refine Below.trans (.inl (sub_le_sub_left a _)) (.inr ?_)
  have p : Price 0 (l.w z) := by
    have s := h.w_v r.src
    dprice c.y.pos [s,show Price (travel c) (l.v z) from r.src.2]
  rw [sub_sub_sub_cancel_left,drop,drop,← sub_div,← mul_sub,sq_sub_sq]
  dprice c.y.pos [h.k,p,e,segment_price ht]

theorem scale : l.scale z ≤ l.scale z' :=
  c.turn_mono _ ((r.order h).mono c.slope_threshold.le)

theorem transverse (t : c.Transverse X (l.depth z')) :
    c.Transverse X (l.depth z) :=
  t.trans (r.order h)

theorem lower {x p} (b : Low p x) (g : p < c.threshold) (a : Fuzzy x (l.depth z)) :
    Fuzzy x (l.depth z') := by
  rcases r.order h with e | e
  · exact a.trans_right e
  · exact a.perturb_right b (e.sub_symm.high g)

theorem bed (b : c.Bed (l.depth z)) : c.Bed (l.depth z') :=
  ⟨r.lower h c.bed_price_lo.low (by eprice [c.y.pos]) b.1,h.bed_upper r.dst⟩

theorem front : c.FrontRow (l.depth z) → c.FrontRow (l.depth z') :=
  r.lower h c.front_price_lo.low (by eprice [c.y.pos])

theorem active : Fuzzy (X/2) (l.depth z) → Fuzzy (X/2) (l.depth z') :=
  r.lower h (show Low (c.ω*0.275) (X/2) by zprice []) (by eprice [c.y.pos])

theorem narrow (a : Price (narrow c) (l.v z)) : Price (narrow c) (l.v z') := by
  rw [← h.narrow_w r.dst]
  obtain ⟨t,ht,e⟩ := r.clock
  dprice c.y.pos [(h.narrow_w r.src).mpr a,e,segment_price ht]

end Return

/-! ## Cell map

We first show stability of a wide neighborhood, then
the precise transverse depth relation.
-/

/-- Wide cell difference. -/
structure Near (c : Chance) (s : ℝ) (z z' : Plane) : Prop where
  fst : High c.loWidth (z'.1-z.1)
  snd : High (c.loWidth-s) (z'.2-z.2)

/-- Actual angular × radial cell (depending on depth).
We work relative to seat, with z.1 = x - seatDepth. -/
def cell (g : GaugeWidth) (z : Plane) : Set Plane :=
  disc (c.normalWidth X g (l.depth z)) z.1 ×ˢ disc (c.loWidth-l.scale z) z.2

def retime (z : Plane) (t : K) := ((l.ticket z).1,t*l.w z)

def move (z) (t) := l.fly (l.retime z t)

namespace Safe
variable {l} (h : l.Safe) {z z' : Plane}
include h

theorem cell_near {g} (e : z' ∈ l.cell g z) : Near c (l.scale z) z z' :=
  ⟨(mem_disc.mp e.1).mono (h.room.normal_ge _ _ _), e.2⟩

theorem near_transverse (e : Near c (l.scale z) z z') (t : c.Transverse X (l.depth z)) :
    c.Transverse X (l.depth z') := by
  refine t.trans (.inr ?_)
  rw [Load.depth,Load.depth,add_sub_add_left_eq_sub]
  exact e.fst.price.mono h.room.lo_threshold.le

theorem width (z) : c.dWidth ≤ c.loWidth-l.scale z := by
  have a : l.scale z ≤ c.dWidth := c.turn_le _ _
  karith [h.room.lo_threshold,c.slope_threshold,a]

theorem near_panel {a b} (p : a ∈ Tick.range c) (e : Near c (l.scale z) a b) :
    b ∈ panel c a.2 := by
  refine ⟨?_,e.snd.mono (h.width z)⟩
  rw [← sub_add_cancel b.1 a.1]
  exact (e.fst.mono h.room.lo_threshold.le).add p.1

variable (m : z ∈ l.strip)
include m

theorem near_slot_iff :
    Near c (l.scale z) (l.slot z) (l.slot z') ↔ Near c (l.scale z) z z' := by
  have e : (l.slot z').2 - (l.slot z).2 = z'.2-z.2 := add_sub_add_left_eq_sub ..
  have d : (l.slot z').1 - (l.slot z).1 =
      (z'.1-z.1) + l.d.k * ((l.v z')^2 - (l.v z)^2)/2 := by
    change l.E z'-l.E z = _
    rw [l.E_top,l.E_top]
    simp only [v,slot]
    karith
  have a (s : High (c.loWidth-l.scale z) (l.v z'-l.v z)) :
      High c.loWidth (l.d.k * ((l.v z')^2 - (l.v z)^2)/2) := by
    have b := (h.scale m).move (s.price.mono (h.width z))
    rw [sq_sub_sq]
    zprice [h.k,(h.scale m).price,b.price,s]
  constructor
  · rintro ⟨r,s⟩
    rw [d] at r
    exact ⟨by simpa only [add_sub_cancel_right] using r.sub (a s),e ▸ s⟩
  · rintro ⟨r,s⟩
    rw [← e] at s
    exact ⟨d.symm ▸ r.add (a s),s⟩

theorem near_patch (e : Near c (l.scale z) z z') : z' ∈ l.patch (l.v z) :=
  h.near_panel m ((h.near_slot_iff m).mpr e)

theorem near_strip (e : Near c (l.scale z) z z') : z' ∈ l.strip :=
  panel_travel m.2 (h.near_patch m e)

/-- On wide cells the ticket depth is indistinguishable
from depth discrepancy. -/
theorem drift_lo [MeridianTheory] [ArcTheory] [Short] :
    High c.loWidth ((l.ticket z).1-(l.slot z).1) :=
  (h.ticket_drift m).high (by eprice [c.y.pos,h.room.2])

variable [MeridianTheory] [ArcTheory] [Short] [ElemTheory]

theorem ticket_near (e : Near c (l.scale z) z z') :
    Near c (l.scale z) (l.ticket z) (l.ticket z') := by
  have a := (h.near_slot_iff m).mpr e
  exact ⟨((h.drift_lo (h.near_strip m e)).sub_trans a.fst).sub_trans (h.drift_lo m).sub_symm,
    ((h.scale m).dial h.k).stable (h.near_patch m e) (in_panel m) a.fst a.snd⟩

theorem of_ticket_near (m' : z' ∈ l.strip)
    (e : Near c (l.scale z) (l.ticket z) (l.ticket z')) :
    Near c (l.scale z) z z' := by
  have d := h.reading (h.ticket m).2 (h.scale_w m)
  have a := d.stable (h.near_panel (h.ticket m) e) (in_panel (h.ticket m)) e.fst e.snd
  rw [h.read_ticket m,h.read_ticket m'] at a
  exact (h.near_slot_iff m).mp
    ⟨((h.drift_lo m').sub_symm.sub_trans e.fst).sub_trans (h.drift_lo m),a⟩

variable {t : K} (ht : t ∈ Icc 0 1)
include ht

theorem retime : l.retime z t ∈ Tick.range c :=
  ⟨(h.ticket m).1,((segment_price ht).mul (h.ticket m).2).mono (zero_add _).symm.le⟩

theorem move_ticket : l.ticket (l.move z t) = l.retime z t :=
  h.ticket_fly (h.retime m ht)

theorem move_clock : l.w (l.move z t) = t*l.w z :=
  congrArg Prod.snd (h.move_ticket m ht)

theorem movement : l.Return z (l.move z t) :=
  ⟨m,h.fly (h.retime m ht),t,ht,by rw [h.move_clock m ht,sub_self]; exact .zero⟩

theorem retime_near (e : Near c (l.scale z) z z') :
    Near c (l.scale (l.move z t)) (l.retime z t) (l.retime z' t) := by
  have a := h.ticket_near m e
  refine ⟨a.fst,?_⟩
  change High _ (t*(l.ticket z').2-t*(l.ticket z).2)
  rw [← mul_sub]
  zprice [segment_price ht,a.snd,(h.movement m ht).scale h]

theorem move_near (e : Near c (l.scale z) z z') :
    Near c (l.scale (l.move z t)) (l.move z t) (l.move z' t) := by
  have m' := h.near_strip m e
  refine h.of_ticket_near (h.movement m ht).dst (h.movement m' ht).dst ?_
  rw [h.move_ticket m ht,h.move_ticket m' ht]
  exact h.retime_near m ht e

theorem move_radial (tr : c.Transverse X (l.depth (l.move z t))) :
    (l.move z t).1 = l.top + t^2 * (z.1-l.top) := by
  have r := h.movement m ht
  rw [h.radial r.dst tr,h.move_clock m ht,h.radial m (r.transverse h tr),drop,drop]
  karith

theorem move_hol (g) : Hol (l.move · t) (l.cell g z) := by
  have k := (h.ticket_hol m.2).mono
    (show l.cell g z ⊆ _ from fun _ e => h.near_patch m (h.cell_near e))
  exact (h.fly_hol (h.retime m ht).2).comp (k.fst.pair ((Hol.const _).mul k.snd))
    (fun _ e => h.near_panel (h.retime m ht) (h.retime_near m ht (h.cell_near e)))

theorem move_cell (g) : MapsTo (l.move · t) (l.cell g z) (l.cell g (l.move z t)) := by
  intro z' e
  have a := h.move_near m ht (h.cell_near e)
  refine ⟨?_,a.snd⟩
  by_cases tr : c.Transverse X (l.depth (l.move z t))
  · have width : c.normalWidth X g (l.depth (l.move z t)) =
        c.normalWidth X g (l.depth z) := by
      unfold Chance.normalWidth
      rw [ite_eq_left tr,ite_eq_left ((h.movement m ht).transverse h tr)]
    rw [mem_disc,h.move_radial m ht tr,
      h.move_radial (h.near_strip m (h.cell_near e)) ht (h.near_transverse a tr),
      add_sub_add_left_eq_sub,← mul_sub,sub_sub_sub_cancel_right,width]
    zprice [segment_price ht,mem_disc.mp e.1]
  · rw [Chance.normal_tangent g tr]
    exact a.fst

end Safe
end Load
end Layout
end

/-!
# Angular dial

Deck-periodic functions detecting nearness to zero and reading
off angles there. They must lift even where not used geometrically;
build them using the global lift of distance to nearest integer.

Also cutting off, and clamping for global liftability.
-/

section

open ZoomCalc T.Glide Set

variable [Zoom]

namespace Layout

def notch (x : K) := |x - (IntK.exists_nearest x).choose|

theorem notch_eq {x z} (h : IntK z) (d : |x-z| ≤ 1/2) : notch x = |x-z| := by
  set y := (IntK.exists_nearest x).choose
  change |x-y| = _
  obtain ⟨a,b⟩ : IntK y ∧ |x-y| ≤ 1/2 := (IntK.exists_nearest x).choose_spec
  rw [abs_le] at d b
  rcases lt_trichotomy y z with s|s|s
  · rw [show x-y = -(x-z) by karith [a.add_one_le h s,d,b],abs_neg]
  · rw [s]
  · rw [show x-y = -(x-z) by karith [h.add_one_le a s,d,b],abs_neg]

open Ultra

theorem lifts_notch : Lifts notch := by
  refine ⟨fun x => |x - round x|, ?_⟩
  intro a _ x h
  obtain ⟨b,k,p⟩ := reads_round h
  rw [notch_eq ⟨round x,k⟩ p]
  exact (h.sub k).abs

theorem notch_period (x) {y} (h : IntK y) : notch (x+y) = notch x := by
  obtain ⟨z,i,d⟩ := IntK.exists_nearest x
  rw [notch_eq (i.add h) (by rwa [add_sub_add_right_eq_sub]),
    add_sub_add_right_eq_sub,notch_eq i d]

theorem notch_zero {x} (h : |x| ≤ 1/2) : notch x = |x| := by
  rw [notch_eq .zero (by rwa [sub_zero]),sub_zero]

section
variable [Request] [Design] [Forecast] {c : Chance}

theorem deck_zero : c.DeckY 0 :=
  ⟨0,by simp [Turn],(mul_zero _).symm⟩

theorem deck_add {x y} (h : c.DeckY x) (g : c.DeckY y) : c.DeckY (x+y) := by
  obtain ⟨u,p,rfl⟩ := h
  obtain ⟨v,q,rfl⟩ := g
  exact ⟨u+v,by rw [Turn,add_div]; exact p.add q,(mul_add ..).symm⟩

theorem deck_neg {x} (h : c.DeckY x) : c.DeckY (-x) := by
  obtain ⟨u,p,rfl⟩ := h
  exact ⟨-u,by rw [Turn,neg_div]; exact p.neg,(mul_neg ..).symm⟩

theorem deck_sub {x y} (h : c.DeckY x) (g : c.DeckY y) : c.DeckY (x-y) :=
  sub_eq_add_neg x y ▸ deck_add h (deck_neg g)

abbrev loop (c : Chance) := c.b.a * (2*K.pi)

/-- Absolute folded angle (distance to nearest deck). -/
def gap (c : Chance) (y : K) := notch (y * (loop c)⁻¹) * loop c

/-- Extension of principal angle, readable at short range. -/
def saw (c : Chance) (y : K) := (notch (y*(loop c)⁻¹ + 1/4) - 1/4) * loop c

theorem lifts_gap : Lifts (gap c) :=
  ((LiftsOn.id.mul (.const _)).post lifts_notch).mul (.const _)

theorem lifts_saw : Lifts (saw c) :=
  ((((LiftsOn.id.mul (.const _)).add (.const _)).post lifts_notch).sub (.const _)).mul (.const _)

end
end Layout

open Layout
namespace Chance.Valid
variable [Request] [Design] [Forecast] {c : Chance} (v : c.Valid)
include v

theorem loop_pos : 0 < loop c := mul_pos v.regular.a.pos (mul_pos zero_lt_two K.pi_pos)

theorem loop_exact : ExactPrice c.annFee (loop c) := by zprice [v.annFee_exact]

theorem loop_deck {y} : c.DeckY y ↔ IntK (y * (loop c)⁻¹) := by
  have e (t) : c.b.a*t*(loop c)⁻¹ = t/(2*K.pi) := by
    have := v.regular.a.pos
    have := K.pi_pos
    unfold loop; field_simp
  constructor
  · rintro ⟨t,h,rfl⟩
    rwa [e]
  · intro h
    have p := mul_div_cancel₀ y v.regular.a.pos.ne'
    exact ⟨_,by rw [Turn,← e,p]; exact h, p.symm⟩

theorem gap_deck (x) {y} (h : c.DeckY y) : gap c (x+y) = gap c x := by
  rw [gap,gap,add_mul,notch_period _ (v.loop_deck.mp h)]

theorem saw_deck (x) {y} (h : c.DeckY y) : saw c (x+y) = saw c x := by
  rw [saw,saw,add_mul,add_right_comm,notch_period _ (v.loop_deck.mp h)]

theorem short {x} (p : High c.annFee x) : |x * (loop c)⁻¹| ≤ 1/4 := by
  have g : High 0 (x * (loop c)⁻¹) := by zprice [p,v.loop_exact]
  exact (g.abs_lt (show Low _ (1/4) by zprice [])).le.trans (abs_of_pos (by norm_num)).le

theorem gap_short {x} (p : High c.annFee x) : gap c x = |x| := by
  rw [gap, notch_zero ((v.short p).trans (by norm_num)),abs_mul,
    abs_of_pos (inv_pos.mpr v.loop_pos), inv_mul_cancel_right₀ v.loop_pos.ne']

theorem saw_short {x} (p : High c.annFee x) : saw c x = x := by
  have a := abs_le.mp (v.short p)
  rw [saw,notch_zero (by rw [abs_le]; constructor <;> karith [a]),
    abs_of_nonneg (by karith [a]),add_sub_cancel_right,
    inv_mul_cancel_right₀ v.loop_pos.ne']

theorem nearest_deck (x) : ∃ y, c.DeckY y ∧ gap c x = |x-y| := by
  obtain ⟨z,h,d⟩ := IntK.exists_nearest (x*(loop c)⁻¹)
  refine ⟨z*loop c,v.loop_deck.mpr ?_,?_⟩
  · rwa [mul_inv_cancel_right₀ v.loop_pos.ne']
  · rw [gap,notch_eq h d,← show ∀ a, |a*loop c| = |a| * loop c from
        fun a => by rw [abs_mul,abs_of_pos v.loop_pos], sub_mul,inv_mul_cancel_right₀ v.loop_pos.ne']

theorem gap_nonneg (x) : 0 ≤ gap c x := by
  obtain ⟨y,_,e⟩ := v.nearest_deck x
  exact e.symm ▸ abs_nonneg _

theorem gap_read {x} (d : High c.annFee (gap c x)) :
    c.DeckY (x-saw c x) ∧ gap c x = |saw c x| := by
  obtain ⟨y,h,e⟩ := v.nearest_deck x
  have a : High c.annFee (x-y) := by zprice [d,e]
  have p := v.saw_deck (x-y) h
  rw [sub_add_cancel,v.saw_short a] at p
  rw [p,sub_sub_cancel]
  exact ⟨h,e⟩

end Chance.Valid

/-! ## Cutoffs -/

namespace Layout

def bump (r x : K) :=
  K.smoothTransition (2 + x*r⁻¹) * K.smoothTransition (2 - x*r⁻¹)

theorem bump_nonneg (r x) : 0 ≤ bump r x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

theorem bump_le (r x) : bump r x ≤ 1 :=
  (mul_le_of_le_one_left
    (K.smoothTransition.nonneg _) (K.smoothTransition.le_one _)).trans (K.smoothTransition.le_one _)

theorem bump_price (r x) : Price 0 (bump r x) :=
  Price.one.of_le (bump_nonneg ..) (bump_le ..)

theorem bump_plateau {r x} (p : 0 < r) (e : |x| ≤ r) : bump r x = 1 := by
  rw [bump,K.smoothTransition.one_of_one_le,K.smoothTransition.one_of_one_le,one_mul]
  all_goals field_simp; karith [abs_le.mp e]

theorem bump_support {r x} (p : 0 < r) (e : bump r x ≠ 0) : |x| < 2*r := by
  by_contra! a
  apply e
  rcases le_abs.mp a with t | t
  · exact mul_eq_zero_of_right _ (K.smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos,← div_eq_mul_inv,le_div_iff₀ p]; exact t))
  · exact mul_eq_zero_of_left (K.smoothTransition.zero_of_nonpos
      (by field_simp; karith [t])) _

theorem bump_hol [ElemTheory] {r p} (h : Low p r) (x) :
    Hol (bump r) (disc p x) := by
  have d {y} (e : y ∈ disc p x) : High 0 (y*r⁻¹-x*r⁻¹) := by
    rw [← sub_mul]
    zprice [mem_disc.mp e,h]
  refine ((hol_smoothTransition (2+x*r⁻¹)).comp
    ((Hol.const 2).add (Hol.id.mul (.const r⁻¹))) ?_).mul
    ((hol_smoothTransition (2-x*r⁻¹)).comp
      ((Hol.const 2).sub (Hol.id.mul (.const r⁻¹))) ?_)
  · intro y e; rw [mem_disc,add_sub_add_left_eq_sub]; exact d e
  · intro y e; rw [mem_disc,sub_sub_sub_cancel_left]; exact (d e).sub_symm

theorem lifts_bump (r) : Lifts (bump r) :=
  (((LiftsOn.const 2).add (LiftsOn.id.mul (.const r⁻¹))).smoothTransition).mul
    (((LiftsOn.const 2).sub (LiftsOn.id.mul (.const r⁻¹))).smoothTransition)

abbrev limit (p : ℝ) := 2 * mon p

def clamp (p : ℝ) (x : K) := max (-limit p) (min x (limit p))

def pin (p : ℝ) := bump (mon p)

theorem lifts_clamp (p) : Lifts (clamp p) :=
  (LiftsOn.const _).max (LiftsOn.id.min (.const _))

theorem lifts_pin (p) : Lifts (pin p) := lifts_bump _

theorem limit_pos (p) : 0 < limit p := mul_pos zero_lt_two (mon_pos _)

variable {p : ℝ} {x : K}

theorem limit_price (h : |x| ≤ limit p) : Price p x :=
  Price.of_abs_le (show Price p (limit p) by zprice []) (h.trans (le_abs_self _))

theorem clamp_price (p x) : Price p (clamp p x) :=
  limit_price (abs_le.mpr
    ⟨le_max_left ..,max_le (neg_le_self (limit_pos p).le) (min_le_right ..)⟩)

theorem pin_plateau (e : High p x) : pin p x = 1 := by
  have a := e.abs_lt (ExactPrice.mon p).low
  rw [abs_of_pos (mon_pos _)] at a
  exact bump_plateau (mon_pos _) a.le

theorem pin_limit (e : pin p x ≠ 0) : |x| ≤ limit p :=
  (bump_support (mon_pos _) e).le

theorem clamp_limit (e : |x| ≤ limit p) : clamp p x = x := by
  rw [clamp,min_eq_left (abs_le.mp e).2,max_eq_right (abs_le.mp e).1]

theorem clamp_high (e : High p x) : clamp p x = x :=
  clamp_limit (pin_limit (by rw [pin_plateau e]; exact one_ne_zero))

end Layout
end

/-!
# Riding the fan

Extend local D constructions globally.

* A tube at margin n controls parabolic depth discrepancy, and
  bounds angular travel. Both conditions survive backward
  transport and cell motion.
* Globally liftable fields are obtained by periodic localization
  and clamping. An auxiliary badge indicates where the fields
  are genuine.
* Here we show the ride laws (except those involving momentum),
  including that through the bed, the badge is safe for marking:
  a point with badge doesn't enter a tube from the outside as it's
  transported back to launch.
-/

section
namespace Layout

open ZoomCalc Set Pencil RoadRates Tick
open Geo (MeridianTheory Short)

variable [Zoom] [Request] [Design] [Forecast] {c : Chance}
local notation "δ" => c.dSlope

namespace Bench
variable (d : Bench c)

/-- Angular chart with a deck shift. -/
def base (k : K) : Plane := (d.seat 2,d.seat 3+k)
abbrev scene (k : K) (z : Plane) := d.base k + z

def localize (q : Plane) : Plane :=
  (q.1-d.seat 2,saw c (q.2-d.seat 3))

theorem scene_add (k k' : K) (z) :
    d.scene (k+k') z = d.scene k z + (0,k') :=
  Prod.ext (add_zero _).symm (by dsimp [scene,base]; abel)

theorem scene_angle (k) (z) : (d.scene k z).2 - d.seat 3 = z.2+k := by
  dsimp [scene,base]; abel

variable (v : c.Valid)
include v

theorem localize_deck (q) {k} (hk : c.DeckY k) :
    d.localize (q+(0,k)) = d.localize q := by
  simp only [localize,Prod.fst_add,Prod.snd_add,add_zero]
  rw [add_sub_right_comm,v.saw_deck _ hk]

theorem localize_scene {k} (hk : c.DeckY k) {z : Plane} (p : High c.annFee z.2) :
    d.localize (d.scene k z) = z := by
  rw [localize,scene_angle,v.saw_deck _ hk,v.saw_short p]
  exact Prod.ext (add_sub_cancel_left ..) rfl

theorem gap_scene {k} (hk : c.DeckY k) {z : Plane} (p : High c.annFee z.2) :
    gap c ((d.scene k z).2 - d.seat 3) = |z.2| := by
  rw [scene_angle,v.gap_deck _ hk,v.gap_short p]

theorem of_gap (q : Plane) (p : High c.annFee (gap c (q.2-d.seat 3))) :
    (∃ k, c.DeckY k ∧ q = d.scene k (d.localize q)) ∧
      gap c (q.2-d.seat 3) = |(d.localize q).2| := by
  obtain ⟨h,e⟩ := v.gap_read p
  exact ⟨⟨_,h,Prod.ext (add_sub_cancel _ _).symm (by dsimp [scene,base,localize]; abel)⟩,e⟩

end Bench

abbrev ycap (c : Chance) := 0.1345*c.ω
abbrev xcap (c : Chance) := (0.4 - κ)*c.ω
abbrev reset (c : Chance) (s : K) := clamp (ycap c) (s*c.dSlope⁻¹)

def Launch.start (l : Launch c) := l.d.seat 3 - δ*l.u

namespace Load
variable (l : Load c)

def clip (z : Plane) : Plane :=
  let y := clamp (ycap c) z.2
  (clamp (xcap c) (l.E z) - l.E (0,y), y)

def proj (q) := l.clip (l.d.localize q)

def badge (q : Plane) :=
  pin (ycap c) (gap c (q.2-l.d.seat 3)) * pin (xcap c) (l.E (l.d.localize q))

/-- Tube cross section at margin r. -/
structure Line (r : K) (z : Plane) : Prop where
  narrow_y : Price (narrow c) z.2
  margin : Fuzzy |l.E z| r

def tube (r : K) (q) :=
  ∃ k, c.DeckY k ∧ ∃ z, l.Line r z ∧ q = l.d.scene k z

def back (z) (s : K) := l.fly ((l.ticket z).1,reset c s)
def bell (z) := δ * l.w z
def rate' (z) := δ⁻¹ * l.rate z

def arrow (ρ : ℕ → K) : Arrow where
  chirp :=
    { freq := 0
      tone := l.tone
      space q := l.phase (l.proj q) }
  tube n := l.tube (ρ n)
  clock q := l.bell (l.proj q)
  path q s := q - l.proj q + l.back (l.proj q) s
  rate q := l.rate' (l.proj q)
  badge := l.badge

theorem clip_E (z) : l.E (l.clip z) = clamp (xcap c) (l.E z) := by
  simp [clip,Launch.E]

theorem clip_eq (z) (a : clamp (xcap c) (l.E z) = l.E z)
    (b : clamp (ycap c) z.2 = z.2) : l.clip z = z := by
  simp only [clip,a,b]
  simp [Launch.E]

variable {l} {r : K} {z z' : Plane}

theorem tube_mono {q} (h : l.tube r q) {r'} (e : r ≤ r') : l.tube r' q := by
  obtain ⟨k,hk,z,g,rfl⟩ := h
  exact ⟨k,hk,z,⟨g.narrow_y,g.margin.trans_right e⟩,rfl⟩

theorem tube_deck {q} (h : l.tube r q) {k'} (g : c.DeckY k') :
    l.tube r (q+(0,k')) := by
  obtain ⟨k,hk,z,e,rfl⟩ := h
  exact ⟨_,deck_add hk g,z,e,(l.d.scene_add ..).symm⟩

theorem Line.price (hr : ExactPrice c.beamWidth r) (a : l.Line r z) :
    Price c.beamWidth (l.E z) :=
  (a.margin.price (abs_nonneg _) hr.price).of_abs_le (le_abs_self _)

theorem Line.also (hr : ExactPrice c.beamWidth r) (a : l.Line r z)
    (d : Price (narrow c) z'.2) (e : High c.beamWidth (l.E z'-l.E z)) :
    l.Line r z' :=
  ⟨d,a.margin.perturb hr.low (e.of_abs_le (abs_abs_sub_abs_le_abs_sub ..))⟩

/-- The projected fields are genuine at this event. -/
structure View (l : Load c) (k : K) (z : Plane) : Prop extends l.Safe where
  deck : c.DeckY k
  mem : z ∈ l.strip
  small_v : Price (narrow c) (l.v z)
  proj : l.proj (l.d.scene k z) = z

local macro "pay" : tactic => `(tactic| eprice [c.y.pos])

namespace Good
variable (h : l.Good)
include h

theorem clip (z) : l.clip z ∈ l.strip := by
  constructor
  · change High _ (l.E (l.clip z))
    rw [l.clip_E]
    exact (clamp_price ..).high (by pay)
  · exact h.turn_price ((clamp_price (ycap c) z.2).mono (by pay))

theorem projected (q) : l.proj q ∈ l.strip := h.clip _

end Good

namespace Safe
variable (h : l.Safe)
include h

theorem short (m : z ∈ l.strip) : High c.annFee z.2 :=
  (h.job m).2.1.high (by eprice [c.y.pos,h.valid.annFee_hi])

theorem narrow_y :
    Price (narrow c) z.2 ↔ Price (narrow c) (l.v z) := by
  change _ ↔ Price _ (δ*l.u+z.2)
  constructor <;> intro a <;> dprice c.y.pos [a,h.price_u]

theorem line_mem (hr : ExactPrice c.beamWidth r) (a : l.Line r z) : z ∈ l.strip :=
  ⟨(a.price hr).high (by pay),(h.narrow_y.mp a.narrow_y).mono (by pay)⟩

theorem of_tube {k} (hk : c.DeckY k) (m : z ∈ l.strip)
    (a : l.tube r (l.d.scene k z)) : l.Line r z := by
  obtain ⟨j,hj,t,b,e⟩ := a
  have p : High c.annFee t.2 := b.narrow_y.high (by eprice [c.y.pos,h.valid.annFee_hi])
  have d := congrArg l.d.localize e
  rw [l.d.localize_scene h.valid hk (h.short m),l.d.localize_scene h.valid hj p] at d
  rwa [d]

variable (hr : ExactPrice c.beamWidth r) {k} (hk : c.DeckY k) (a : l.Line r z)
include hr hk a

theorem line_view : l.View k z := by
  have m := h.line_mem hr a
  refine ⟨h,hk,m,h.narrow_y.mp a.narrow_y,?_⟩
  rw [proj,l.d.localize_scene h.valid hk (h.short m)]
  exact l.clip_eq z (clamp_high ((a.price hr).high (by pay)))
    (clamp_high (a.narrow_y.high (by pay)))

theorem badge : l.badge (l.d.scene k z) = 1 := by
  have p := h.short (h.line_mem hr a)
  rw [Load.badge,l.d.localize_scene h.valid hk p,l.d.gap_scene h.valid hk p,
    pin_plateau (a.narrow_y.abs.high (by pay)),pin_plateau ((a.price hr).high (by pay)),one_mul]

omit hr hk a

theorem view_of_badge {q : Plane} (b : c.Bed q.1) (e : l.badge q ≠ 0) :
    ∃ k z, l.View k z ∧ q = l.d.scene k z := by
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp e
  have f := pin_limit i
  obtain ⟨⟨k,hk,d⟩,s⟩ := l.d.of_gap h.valid q
    ((limit_price f).high (by eprice [c.y.pos,h.valid.annFee_hi]))
  have t : l.proj q = l.d.localize q :=
    l.clip_eq _ (clamp_limit (pin_limit j))
      (clamp_limit (by rwa [s,abs_abs] at f))
  have m := h.projected q
  rw [t] at m
  rw [d] at b
  exact ⟨_,_,⟨h,hk,m,h.narrow_bed m b, by rwa [← d]⟩,d⟩

theorem proj_deck (q) (hk : c.DeckY k) : l.proj (q+(0,k)) = l.proj q :=
  congrArg l.clip (l.d.localize_deck h.valid q hk)

include hr a

theorem line_cell {g} (e : z' ∈ l.cell g z) : l.Line r z' := by
  have d := h.cell_near e
  refine a.also hr ?_
    (((h.near_slot_iff (h.line_mem hr a)).mpr d).fst.mono h.room.beam_lo.le)
  rw [← sub_add_cancel z'.2 z.2]
  exact ((d.snd.price.mono (h.width z)).mono (by pay)).add a.narrow_y

end Safe

section
variable [MeridianTheory] [ArcTheory] [Short]

theorem Good.back_range (h : l.Good) (m : z ∈ l.strip) (s) :
    ((l.ticket z).1,reset c s) ∈ Tick.range c :=
  ⟨h.ticket_depth m,(clamp_price (ycap c) _).mono (by pay)⟩

namespace Family
variable {I T : Type} [Reps I T] {S : Set I} {L : I → Load c} (F : Family S L)
include F

variable {q : I → Plane} (e : LiftsOn q S)
include e

omit [MeridianTheory] [ArcTheory] [Short] in
theorem localize : LiftsOn (fun i => (L i).d.localize (q i)) S :=
  (e.fst.sub (F.launch.frame.seat.apply 2)).pair
    ((e.snd.sub (F.launch.frame.seat.apply 3)).post lifts_saw)

variable [GenericTheory] [TransferTheory] [FilterTheory]

theorem clip : LiftsOn (fun i => (L i).clip (q i)) S := by
  have d := e.snd.post (lifts_clamp (ycap c))
  exact (((F.launch.E e).post (lifts_clamp (xcap c))).sub
    (F.launch.E ((LiftsOn.const 0).pair d))).pair d

theorem proj : LiftsOn (fun i => (L i).proj (q i)) S :=
  F.clip (F.localize e)

variable (ρ : ℕ → K)

theorem badge : LiftsOn (fun i => ((L i).arrow ρ).badge (q i)) S :=
  (((e.snd.sub (F.launch.frame.seat.apply 3)).post lifts_gap).post
    (lifts_pin (ycap c))).mul ((F.launch.E (F.localize e)).post (lifts_pin (xcap c)))

theorem space : LiftsOn (fun i => ((L i).arrow ρ).chirp.space (q i)) S :=
  F.phase (F.proj e) (fun i h => (F.good i h).projected _)

theorem bell : LiftsOn (fun i => ((L i).arrow ρ).clock (q i)) S :=
  (LiftsOn.const _).mul
    (F.ticket (F.proj e) (fun i h => (F.good i h).projected _)).snd

variable [ElemTheory]

theorem cadence : LiftsOn (fun i => ((L i).arrow ρ).rate (q i)) S :=
  (LiftsOn.const _).mul (F.rate (F.proj e) (fun i h => (F.good i h).projected _))

theorem path {s} (p : LiftsOn s S) :
    LiftsOn (fun i => ((L i).arrow ρ).path (q i) (s i)) S :=
  (e.sub (F.proj e)).add (F.fly
    ((F.ticket (F.proj e) (fun i h => (F.good i h).projected _)).fst.pair
      ((p.mul (.const δ⁻¹)).post (lifts_clamp (ycap c))))
    (fun i h => (F.good i h).back_range ((F.good i h).projected _) _))

end Family

end

/-! ## Real rides -/

def Time (c : Chance) (s : K) := Price (narrow c) (s*c.dSlope⁻¹)

variable {s k : K}

theorem Time.reset (p : Time c s) : reset c s = s*δ⁻¹ :=
  clamp_high (Price.high p (by pay))

theorem Time.mul (p : Time c s) {t : K} (ht : t ∈ Icc 0 1) : Time c (t*s) := by
  rw [Time,mul_assoc]
  exact ((segment_price ht).mul p).mono (zero_add _).symm.le

theorem Time.cost (p : Time c s) : Price (narrow c + c.dWidth) s := by
  unfold Time at p
  zprice [p]

theorem scaled_error {u} (e : Price c.ω (u-s)) :
    Price c.threshold (u*δ⁻¹ - s*δ⁻¹) := by
  rw [← sub_mul]
  dprice c.y.pos [e]

theorem Time.add (p : Time c s) {u} (e : Price c.ω (u-s)) : Time c u := by
  unfold Time at *
  dprice c.y.pos [p,scaled_error e]

theorem time_zero : Time c 0 := by rw [Time,zero_mul]; exact .zero

theorem bell_norm : l.bell z * δ⁻¹ = l.w z := by
  rw [bell,mul_comm δ,mul_inv_cancel_right₀ (mon_pos _).ne']

namespace View
variable (h : l.View k z) (ρ : ℕ → K)
include h

local notation "q" => l.d.scene k z

theorem clock : (l.arrow ρ).clock q = l.bell z := by
  simp only [arrow,h.proj]

theorem space : (l.arrow ρ).chirp.space q = l.phase z := by
  simp only [arrow,h.proj]

theorem cadence : (l.arrow ρ).rate q = l.rate' z := by
  simp only [arrow,h.proj]

theorem path (s) : (l.arrow ρ).path q s = l.d.scene k (l.back z s) := by
  simp only [arrow,h.proj]
  rw [Bench.scene,add_sub_cancel_right]

theorem time : Time c (l.bell z) := by
  rw [Time,bell_norm]
  exact (h.narrow_w h.mem).mpr h.small_v

theorem interval (p : s ∈ (l.arrow ρ).interval c q) : Time c s := by
  obtain ⟨t,ht,e⟩ := p
  rw [h.clock ρ] at e
  exact (h.time.mul ht).add e

theorem move {t : K} (ht : t ∈ Icc 0 1) :
    (l.arrow ρ).move q t = l.d.scene k (l.move z t) := by
  rw [Arrow.move,h.clock ρ,h.path ρ,back,(h.time.mul ht).reset,mul_assoc,bell_norm]
  rfl

variable [MeridianTheory] [ArcTheory] [Short] [ElemTheory]

theorem endpt : (l.arrow ρ).path q ((l.arrow ρ).clock q) = q := by
  rw [h.clock ρ,h.path ρ,back,h.time.reset,bell_norm,h.fly_ticket h.mem]

theorem back_mem (s) : l.back z s ∈ l.strip :=
  h.fly (h.back_range h.mem s)

theorem back_label (s) : (l.ticket (l.back z s)).1 = (l.ticket z).1 := by
  rw [back,h.ticket_fly (h.back_range h.mem s)]

theorem back_drift (s) : High c.loWidth (l.E (l.back z s)-l.E z) := by
  have d := h.drift_lo (h.back_mem s)
  rw [h.back_label] at d
  exact d.sub_symm.sub_trans (h.drift_lo h.mem)

variable (p : Time c s)
include p

theorem back_w : l.w (l.back z s) = s*δ⁻¹ :=
  (congrArg Prod.snd (h.ticket_fly (h.back_range h.mem s))).trans p.reset

theorem back_clock : l.bell (l.back z s) = s := by
  rw [bell,h.back_w p,mul_comm s,mul_inv_cancel_left₀ (mon_pos _).ne']

theorem back_small : Price (narrow c) (l.back z s).2 := by
  rw [h.narrow_y,← h.narrow_w (h.back_mem s),h.back_w p]
  exact p

theorem back_line (hr : ExactPrice c.beamWidth r) :
    l.Line r (l.back z s) ↔ l.Line r z :=
  ⟨fun a => a.also hr (h.narrow_y.mpr h.small_v)
      (((h.back_drift s).mono h.room.beam_lo.le).sub_symm),
   fun a => a.also hr (h.back_small p) ((h.back_drift s).mono h.room.beam_lo.le)⟩

theorem path_hol : Hol ((l.arrow ρ).path q) (disc c.ω s) := by
  have f : Hol (l.back z) (disc c.ω s) := by
    refine (h.fly_hol (h.back_range h.mem s).2).comp
      ((Hol.const _).pair ?_) (fun u e => ⟨h.ticket_depth h.mem,?_⟩)
    · exact (Hol.id.mul (.const δ⁻¹)).congr (fun u e => (p.add (mem_disc.mp e).price).reset.symm)
    · change reset c u ∈ disc _ (reset c s)
      rw [(p.add (mem_disc.mp e).price).reset,p.reset]
      exact (scaled_error (mem_disc.mp e).price).high (by pay)
  exact ((Hol.const _).add f).congr (fun u _ => (h.path ρ u).symm)

omit p

theorem course :
    difZ ((l.arrow ρ).path q) ((l.arrow ρ).clock q) 1 =
      (l.arrow ρ).rate q • tailXY (l.velocity z) := by
  let f (w : K) := l.fly ((l.ticket z).1,w)
  have a : HolAt f (l.w z) :=
    ⟨_,(h.fly_hol (h.ticket h.mem).2).comp
      ((Hol.const _).pair Hol.id) (fun _ e => ⟨h.ticket_depth h.mem,e⟩)⟩
  have b : HasDifZ (fun u => u*δ⁻¹) (l.bell z) 1 (δ⁻¹ • (1 : K)) :=
    (HasDifZ.id.mul (.const δ⁻¹)).congr_value (by simp)
  have d := ((HasDifZ.const (l.d.base k)).add
    (b.comp (g := f) (by rw [bell_norm]; exact a)))
  have dx : difZ f (l.w z) 1 = _ := (h.fly_dif h.mem).difZ
  rw [zero_add,bell_norm,a.difZ_dir_smul,dx,← mul_smul] at d
  rw [h.clock ρ,h.cadence ρ]
  refine (d.congr (eventually_nhdsZ_iff.mpr ⟨c.ω,fun u e => ?_⟩)).difZ
  rw [h.path ρ,back,(h.time.add e).reset]

theorem returns (i : s ∈ (l.arrow ρ).interval c q) : l.Return z (l.back z s) := by
  have p := h.interval ρ i
  obtain ⟨t,ht,e⟩ := i
  refine ⟨h.mem,h.back_mem s,t,ht,?_⟩
  rw [h.back_w p,← bell_norm (z := z),← mul_assoc,← h.clock ρ]
  exact scaled_error e

theorem launch_zero : l.w (l.back z 0) = 0 := by rw [h.back_w time_zero,zero_mul]

theorem launch : c.DeckY (((l.arrow ρ).path q 0).2 - l.start) := by
  have a := (h.w_zero (h.back_mem 0)).mp h.launch_zero
  change δ*l.u+(l.back z 0).2 = 0 at a
  rw [h.path ρ,Launch.start,sub_sub_eq_add_sub,add_sub_right_comm,
    l.d.scene_angle,add_right_comm,add_comm _ (δ*l.u),a,zero_add]
  exact h.deck

theorem bend : ¬ c.Transverse (center c) ((l.arrow ρ).foot q) := by
  rw [Arrow.foot,h.path ρ]
  exact h.turn (h.back_mem 0) h.launch_zero

omit [MeridianTheory] [ArcTheory] [Short] [ElemTheory] in
theorem started (d : c.DeckY ((l.d.scene k z).2-l.start)) : (l.arrow ρ).clock q = 0 := by
  have a := deck_sub d h.deck
  rw [Launch.start,sub_sub_eq_add_sub,add_sub_right_comm,l.d.scene_angle,
    add_sub_right_comm,add_sub_cancel_right,add_comm] at a
  have e := h.valid.saw_deck 0 (show c.DeckY (l.v z) from a)
  rw [zero_add,h.valid.saw_short High.zero,
    h.valid.saw_short (h.small_v.high (by eprice [c.y.pos,h.valid.annFee_hi]))] at e
  rw [h.clock ρ,bell,(h.w_zero h.mem).mpr e,mul_zero]

variable {n : ℕ} (hr : ExactPrice c.beamWidth (ρ n))
include hr

theorem return_tube (p : Time c s)
    (a : (l.arrow ρ).tube n ((l.arrow ρ).path q s)) :
    (l.arrow ρ).tube n q := by
  rw [h.path ρ] at a
  exact ⟨k,h.deck,z,(h.back_line p hr).mp (h.of_tube h.deck (h.back_mem s) a),rfl⟩

theorem marginal : (l.arrow ρ).Marginal n l.start q where
  path ht a := h.return_tube ρ hr (by rw [h.clock ρ]; exact h.time.mul ht) a
  launch a := h.return_tube ρ hr time_zero (by
    have d := tube_deck a (h.launch ρ)
    simp [Arrow.foot] at d
    exact d)

end View

section ChangeCell
variable (R : Road) (hc : R.c = c) (hx : R.center = center c)
include hc hx

theorem scene_cell (g) :
    l.d.scene k z' ∈ R.cellXY g (l.d.scene k z) ↔ z' ∈ l.cell g z := by
  subst c
  simp only [Road.cellXY,hx,mem_prod,mem_disc,Bench.scene,Prod.fst_add,Prod.snd_add,
    add_sub_add_left_eq_sub]
  rfl

theorem of_scene_cell (g) {q} (e : q ∈ R.cellXY g (l.d.scene k z)) :
    q - l.d.base k ∈ l.cell g z :=
  (scene_cell R hc hx (k := k) g).mp (by rw [Bench.scene,Bench.scene,add_sub_cancel]; exact e)

theorem exists_cell (g) {q} (e : q ∈ R.cellXY g (l.d.scene k z)) :
    ∃ z' ∈ l.cell g z, q = l.d.scene k z' :=
  ⟨_,of_scene_cell R hc hx g e,(add_sub_cancel ..).symm⟩

theorem hol_cell {A : Type} [Arcs A] (g)
    {u w : Plane → A} (h : Hol u (l.cell g z))
    (eqn : ∀ z' ∈ l.cell g z, w (l.d.scene k z') = u z') :
    Hol w (R.cellXY g (l.d.scene k z)) :=
  (h.comp (Hol.id.sub (.const _)) (fun _ => of_scene_cell R hc hx g)).congr (by
    intro q e
    obtain ⟨z',d,rfl⟩ := exists_cell R hc hx g e
    dsimp only
    rw [eqn _ d,Bench.scene,add_sub_cancel_left])

end ChangeCell

namespace Safe
variable [MeridianTheory] [ArcTheory] [Short] [ElemTheory]
variable (h : l.Safe) (ρ : ℕ → K) {n : ℕ} (hr : ExactPrice c.beamWidth (ρ n))
variable (hk : c.DeckY k) (a : l.Line (ρ n) z)
include h hr hk a

local notation "q" => l.d.scene k z

variable (R : Road) (hc : R.c = c) (hx : R.center = center c)
include hc hx

theorem law (i : s ∈ (l.arrow ρ).interval c q) :
    (l.arrow ρ).PathLaw R n q s := by
  subst c
  have m := h.line_view hr hk a
  have p := m.interval ρ i
  have r := m.returns ρ i
  have b := (m.back_line p hr).mpr a
  have j := h.line_view hr hk b
  constructor
  · rw [m.path ρ]
    exact ⟨k,hk,_,b,rfl⟩
  · rw [m.path ρ]
    exact r.bed h
  · rw [m.path ρ]
    exact r.front h
  · rw [m.path ρ,hx]
    exact r.active h
  · rw [m.path ρ,Bench.scene,Bench.scene,Prod.snd_add,Prod.snd_add,
      add_sub_add_left_eq_sub]
    exact (h.job j.mem).2.1.sub (h.job m.mem).2.1
  · rw [m.path ρ,j.clock ρ,m.back_clock p]
  · intro t _
    rw [m.path ρ,Arrow.move,j.clock ρ,m.back_clock p,j.path ρ,m.path ρ]
    rw [back,m.back_label]
    rfl
  · exact m.path_hol ρ p

theorem stable (g) : (l.arrow ρ).Stable R n q g := by
  have m := h.line_view hr hk a
  have j (z' : Plane) (e : z' ∈ l.cell g z) :=
    h.line_view hr hk (h.line_cell hr a e)
  have d : l.cell g z ⊆ l.patch (l.v z) :=
    fun _ e => h.near_patch m.mem (h.cell_near e)
  constructor
  · intro u e
    obtain ⟨y,f,rfl⟩ := exists_cell R hc hx g e
    exact ⟨k,hk,y,h.line_cell hr a f,rfl⟩
  · exact hol_cell R hc hx g (h.phase_hol.mono (fun z' e => (j z' e).mem))
      (fun _ e => (j _ e).space ρ)
  · exact hol_cell R hc hx g
      ((Hol.const _).mul ((h.ticket_hol m.mem.2).mono d).snd)
      (fun _ e => (j _ e).clock ρ)
  · exact hol_cell R hc hx g ((Hol.const _).mul ((h.rate_hol m.mem.2).mono d))
      (fun _ e => (j _ e).cadence ρ)
  · intro t ht
    exact hol_cell R hc hx g ((Hol.const _).add (h.move_hol m.mem ht g))
      (fun _ e => (j _ e).move ρ ht)
  · intro t ht u e
    obtain ⟨y,f,rfl⟩ := exists_cell R hc hx g e
    dsimp only
    rw [m.move ρ ht,(j y f).move ρ ht,scene_cell R hc hx]
    exact h.move_cell m.mem ht g f

end Safe
end Load
end Layout
end

/-!
# Reading bearings in the fan

Momentum estimates; this finishes construction of D arrows.
Then put the paraxial estimates in terms of observables for use in
meeting and clearance. Bearings read *at a point*; the point's
reference optics can replace the slightly different ones used in
laying out the beams. This allows a common leading formula for all
the beams passing through a point.
-/

namespace Layout

open ZoomCalc Set Pencil RoadRates Bench
open Geo (MeridianTheory Short)
open T.Glide (PocketTheory)
open scoped Matrix Filter

variable [Zoom] [Request] [Design] [Forecast] {c : Chance}

namespace Load
variable (l : Load c) (ρ : ℕ → K)

abbrev cov (z : Plane) := l.P (l.job z)
abbrev shot (z : Plane) := l.aim (l.job z)
abbrev mass := heft c l.tone

theorem arrow_tempo : (l.arrow ρ).chirp.tempo c = l.tempo := mul_assoc ..

theorem mass_eq : (l.arrow ρ).chirp.tempo c / c.brass = l.mass := by
  rw [l.arrow_tempo,div_eq_mul_inv]
  rfl

theorem Good.tempo {l : Load c} (h : l.Good) : l.tempo ≠ 0 :=
  left_ne_zero_of_mul h.heavy.low.ne_zero

def desk (k) (u : KV 4) := tailXY u - l.d.base k
def depart (k) (u : KV 4) := l.job (l.desk k u)

theorem depart_dif (k u v) : HasDifZ (l.depart k) u v (0,tailXY v) :=
  (HasDifZ.const _).pair
    ((((HasDifZ.id.apply 2).pair (HasDifZ.id.apply 3)).sub (.const _)).congr_value (sub_zero _))

/-- Through spacetime point u in a tube. -/
structure Sees (k : K) (z : Plane) (u : KV 4) : Prop extends l.View k z where
  tube : ∃ r, ExactPrice c.beamWidth r ∧ l.Line r z
  tail : tailXY u = l.d.scene k z

variable {l} {k : K} {z : Plane} {u : KV 4}

theorem Safe.sees (h : l.Safe) {r} (hr : ExactPrice c.beamWidth r)
    (hk : c.DeckY k) (a : l.Line r z) (e : tailXY u = l.d.scene k z) :
    l.Sees k z u :=
  ⟨h.line_view hr hk a,⟨r,hr,a⟩,e⟩

namespace Sees
variable (w : l.Sees k z u)
include w

theorem job : l.job z ∈ l.jobs count := w.good.job w.mem

theorem desk : l.desk k u = z := by rw [Load.desk,w.tail,scene,add_sub_cancel_left]

theorem depart : l.depart k u = l.job z := by rw [Load.depart,w.desk]

theorem nearby : ∀ᶠ v in nhdsZ u, l.Sees k (l.desk k v) v := by
  let p := c.normalWidth (center c) .glow (l.depth z)
  let q := c.loWidth-l.scale z
  obtain ⟨r,hr,a⟩ := w.tube
  refine eventually_nhdsZ_iff.mpr ⟨max p q + 1,fun v e =>
    w.sees hr w.deck (w.line_cell hr a (g := .glow) ?_) (add_sub_cancel ..).symm⟩
  have f : Price (max p q+1) (l.desk k v - z) := by
    rw [← w.desk,Load.desk,Load.desk,sub_sub_sub_cancel_right]
    exact ⟨e 2,e 3⟩
  exact ⟨f.1.high ((le_max_left p q).trans_lt (lt_add_one _)),
    f.2.high ((le_max_right p q).trans_lt (lt_add_one _))⟩

theorem event_phase :
    (l.arrow ρ).chirp.phase c 0 u = l.tempo*u 0 + (l.tempo*l.G (l.depart k u)+l.offset) := by
  have e : (l.arrow ρ).chirp.axial c = 0 := by
    simp [arrow,Chirp.axial]
  rw [w.depart,Chirp.phase_eq,l.arrow_tempo,e]
  dsimp only
  rw [show (u 2,u 3) = _ from w.tail,w.space ρ]
  simp [Load.phase]

variable [ArcTheory]

theorem d_depart {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Launch.Job count → A} (hf : Hol f (l.jobs count)) (v) :
    HasDifZ (fun t => f (l.depart k t)) u v (difZ f (l.job z) (0,tailXY v)) := by
  rw [← w.depart]
  exact (l.depart_dif k u v).comp (w.at_job hf (by rw [w.depart]; exact w.job))

variable [MeridianTheory] [Short]

theorem shot : High (cost c) (l.shot z) := w.firing w.job

theorem action (v) : difZ ((l.arrow ρ).chirp.phase c 0) u v =
    l.tempo * (l.cov z ⬝ᵥ v) := by
  have a := w.d_depart w.hol_G v
  rw [(w.jet w.job _).difZ] at a
  dsimp only [tailXY] at a
  rw [val_zero,mul_zero,add_zero] at a
  refine HasDifZ.difZ ?_
  refine ((((HasDifZ.id.apply 0).const_smul l.tempo).add
    ((a.const_smul l.tempo).add (.const l.offset))).congr_value ?_).congr
    (w.nearby.mono fun _ h => (h.event_phase ρ).symm)
  have t : l.cov z 0 = 1 := w.P_time w.shot
  have x : l.cov z 1 = 0 := (w.P_axis w.shot).trans w.axis
  rw [dotProduct,Fin.sum_univ_four,t,x,smul_eq_mul,smul_eq_mul,one_mul,zero_mul,
    add_zero,add_zero,add_assoc,← mul_add]

theorem momentum : (l.arrow ρ).chirp.momentum c u = l.tempo • l.cov z := by
  ext i
  rw [Chirp.momentum,w.action ρ,dotProduct_single,mul_one]
  rfl

theorem p : (l.arrow ρ).p c u = l.cov z := by
  rw [Arrow.p,l.arrow_tempo,w.momentum ρ,inv_smul_smul₀ w.tempo]

theorem hess {e} (d : Price 0 e) :
    Price (-0.02*c.ω) (difZ ((l.arrow ρ).p c) u e) := by
  have t := (w.d_depart w.hol_P e).congr (g := (l.arrow ρ).p c)
    (w.nearby.mono fun _ h => (h.p ρ).symm)
  rw [t.difZ]
  exact w.hessian w.job ⟨Price.zero,d 2,d 3⟩

theorem same : Same c (l.d.hit (l.shot z)).1 u := by
  have x : (l.d.hit (l.shot z)).1 2 - l.d.seat 2 = z.1 := w.hit_x w.shot
  have y : (l.d.hit (l.shot z)).1 3 - l.d.seat 3 = z.2 := w.hit_y w.shot
  have t : u 2 = l.d.seat 2 + z.1 := congrArg Prod.fst w.tail
  have s : u 3 = l.d.seat 3 + k + z.2 := congrArg Prod.snd w.tail
  exact ⟨by rw [t,← x,add_sub_cancel], by
    rw [s,add_right_comm,← y,add_sub_cancel,add_sub_cancel_left]
    exact w.deck⟩

variable [PocketTheory]

theorem inverse : (c.b.gPocket u)⁻¹ *ᵥ l.cov z = l.velocity z :=
  w.hit_inverse w.shot w.same

theorem v : (l.arrow ρ).v c u = l.velocity z := by
  rw [Arrow.v,w.p ρ,w.inverse]

theorem ray {t} (ht : cost c < t) (pr : Price t (l.shot z)) :
    l.d.ReadsRay (l.shot z) u (t-2*cost c) :=
  w.reads ht pr w.same

theorem pilot : (l.arrow ρ).Pilot c u := by
  have a := w.ray (by eprice [c.y.pos]) (w.aim_price w.job)
  constructor
  · rw [w.p ρ,w.v ρ]
    exact w.eikonal w.shot
  · rw [w.p ρ]
    exact a.aim.mono (by eprice [c.y.pos])
  · exact fun _ => w.hess ρ
  · rw [w.v ρ]
    have d : High 0 (l.velocity z 3 - l.d.h) :=
      a.speed.high (by eprice [c.y.pos])
    have e := d.abs_lt (show Low 0 0.01 by ezprice [])
    rw [abs_of_pos (by norm_num : (0:K)<0.01),abs_lt] at e
    karith [e,abs_le.mp w.h_bound]

end Sees

def Open (l : Load c) : Prop :=
  ∀ k, c.DeckY k → ∀ y, Price (narrow c) y → c.d.Ap c.b 520 (l.d.seat 3 + k + y)

theorem Safe.ready [MeridianTheory] [ArcTheory] [Short] [PocketTheory] [ElemTheory]
    (h : l.Safe) (ap : l.Open) (r : ∀ n, ExactPrice c.beamWidth (ρ n))
    (R : Road) (hc : R.c = c) (hx : R.center = center c) :
    (l.arrow ρ).Ready R l.start := by
  subst c
  constructor
  · rfl
  · exact h.mesh
  · rw [l.mass_eq]
    exact h.heavy
  · intro y hy q
    simp only [arrow,h.proj_deck q hy]
  · rintro n q _ ⟨k,hk,z,a,rfl⟩
    have m := h.line_view (r n) hk a
    constructor
    · exact ap k hk _ a.narrow_y
    · exact h.narrow_depth m.mem m.small_v
    · exact h.roof m.mem
    · exact h.badge (r n) hk a
    · rw [m.clock ρ]
      exact m.time.cost.mono (by eprice [R.c.y.pos])
    · rw [m.cadence ρ,rate']
      dprice R.c.y.pos [h.rate_exact m.mem]
    · rw [m.cadence ρ,rate']
      exact mul_ne_zero (inv_ne_zero (mon_pos _).ne') (h.rate_exact m.mem).low.ne_zero
    · exact fun _ e => (h.sees (r n) hk a e).pilot ρ
    · exact h.stable ρ (r n) hk a R rfl hx
    · exact h.law ρ (r n) hk a R rfl hx
    · exact m.endpt ρ
    · intro u e
      rw [(h.sees (r n) hk a e).v ρ,m.course ρ]
    · exact m.launch ρ
    · rw [hx]
      exact m.bend ρ
    · exact m.started ρ
    · intro y hy
      exact tube_deck ⟨k,hk,z,a,rfl⟩ hy
    · intro y hy
      simp only [arrow,h.proj_deck _ hy]
    · intro y hy
      simp only [arrow,h.proj_deck _ hy]
    · intro y t hy _
      simp only [Arrow.move,arrow,h.proj_deck _ hy]
      rw [add_sub_right_comm,add_right_comm]
  · intro n q _ b d
    obtain ⟨k,z,m,rfl⟩ := h.view_of_badge b d
    exact m.marginal ρ (r n)

end Load

/-! ## Bearings

At any point we can read screen slope and charge for
every passing beam there, relative to common optics.
In screen coordinates it then takes only a quadratic formula
to compare any two momenta.
-/

local notation "δ" => c.dSlope

abbrev keel (c : Chance) (u : KV 4) := (spot c u).k
abbrev stretch (c : Chance) (u : KV 4) := (spot c u).stretch

def long (c : Chance) (u p : KV 4) := (spot c u).screen p 1
def cross (c : Chance) (u p : KV 4) := (spot c u).screen p 3

abbrev coarse (c : Chance) := 0.1345*c.ω

def pair (c : Chance) (u p q : KV 4) := p ⬝ᵥ ((c.b.gPocket u)⁻¹ *ᵥ q)

/-- Leading observations at spacetime point u, of momentum p
normalized to unit tempo and relative to nominal angular
offset v from the turn. -/
structure Bearing (c : Chance) (u p : KV 4) (v : K) : Prop where
  ref : (spot c u).Tangent
  curve : |keel c u - 1| ≤ 0.02
  travel : Price (narrow c) v
  null : pair c u p p = 0
  axis : (spot c u).screen p 2 = 0
  charge : Price (coarse c) (long c u p - 1)
  screen : Price (2*coarse c) (cross c u p - stretch c u * v)

variable {l : Load c} {k : K} {z : Plane} {u : KV 4}
local macro "pay" : tactic => `(tactic| eprice [c.y.pos])

namespace Load.Sees
variable (w : l.Sees k z u)
include w

theorem angle_y : Price (narrow c) z.2 := w.narrow_y.mpr w.small_v

theorem depth_x : Price (2*narrow c) z.1 := by
  dprice c.y.pos [l.E_top z,show High c.threshold (l.E z) from w.mem.1,w.top_price,w.k,
    show Price (narrow c) (l.turn z.2) from w.small_v]

variable [MeridianTheory] [ArcTheory] [Short]

theorem tilt : Price c.dWidth (l.q+l.fix (l.job z)) := by
  dprice c.y.pos [w.fix_mem w.job,w.q_price]

variable [PocketTheory]

theorem reads :
    l.d.ReadsRay (l.shot z) u (narrow c - 2*cost c) :=
  w.ray (by pay) (((w.tilt.mono (by pay)).pair (w.depth_x.mono (by pay))).pair w.angle_y)

theorem close_charge (y : Price c.dWidth z.2) :
    Price (0.18*c.ω) (long c u (l.cov z)-1) :=
  (w.ray (by pay) ((w.tilt.pair (w.depth_x.mono (by pay))).pair y)).long.mono (by pay)

theorem k_drift : Price (coarse c) (keel c u-l.d.k) :=
  w.reads.gap.2.2.mono (by pay)

theorem k_price : ExactPrice 0 (keel c u) := by
  dprice c.y.pos [w.k_drift,w.k]

theorem near_one : |keel c u - 1| ≤ 0.02 := by
  have d := (w.k_drift.high (show 0 < coarse c by pay)).abs_lt
    (show Low 0 0.01 by ezprice [])
  rw [abs_of_pos (by norm_num : (0:K)<0.01),abs_lt] at d
  rw [abs_le]
  constructor <;> karith [d,abs_le.mp w.curve]

theorem h_drift : Price (coarse c) ((spot c u).h-l.d.h) :=
  w.reads.gap.1.mono (by pay)

theorem ruler_drift : Price (coarse c) ((spot c u).ruler-l.d.ruler) :=
  w.reads.gap.2.1.mono (by pay)

theorem stretch_drift : Price (coarse c) (stretch c u-l.d.stretch) := by
  unfold stretch Bench.stretch
  dprice c.y.pos [w.k_drift,w.h_drift,w.ruler_drift,w.k,w.k_price,w.h_exact,
    w.reads.ref.h_exact,w.ruler_exact,w.reads.ref.ruler_exact]

/-- The actual beam is close also to the common parabola at u. -/
theorem residual : Price (0.403*c.ω)
    (z.1 + keel c u*((l.v z)^2-(δ*l.u)^2)/2 - l.E z) := by
  rw [l.E_top,Launch.top]
  convert show Price (0.403*c.ω) ((keel c u-l.d.k)*((l.v z)^2-(δ*l.u)^2)/2) by
    dprice c.y.pos [w.k_drift,w.small_v,w.price_u] using 1
  simp only [Load.v,slot]
  karith

omit [PocketTheory] in
theorem ray_x :
    Price (2*coarse c) (l.velocity z 2 - l.d.h*(-l.d.k*l.v z)) := by
  have d : Price (2*coarse c)
      (l.velocity z 2 - l.d.h*(l.d.A*(l.q+l.fix (l.job z))-l.d.k*z.2)) :=
    (w.n_radial (by pay) (w.tilt.mono (by pay)) (w.depth_x.mono (by pay)) w.angle_y).mono (by pay)
  rw [mul_add,w.rotate] at d
  have p : Price (2*coarse c) (l.d.h*(l.d.A*l.fix (l.job z))) := by
    dprice c.y.pos [w.h_exact,w.A_exact,w.fix_mem w.job]
  convert d.add p using 1
  change _ - _*(-l.d.k*(δ*l.u + z.2)) = _
  karith

theorem bearing : Bearing c u (l.cov z) (l.v z) where
  ref := w.reads.ref
  curve := w.near_one
  travel := w.small_v
  null := by rw [pair,w.inverse]; exact w.eikonal w.shot
  axis := w.reads.axial
  charge := w.reads.long.mono (by pay)
  screen := by
    have e : l.velocity z 2 = (spot c u).ruler * cross c u (l.cov z) :=
      w.reads.radial
    have d : Price (2*coarse c)
        (l.d.h*(-l.d.k*l.v z) - (spot c u).h*(-keel c u*l.v z)) := by
      dprice c.y.pos [w.h_exact,w.k,w.small_v,w.k_drift,w.h_drift]
    have s : (spot c u).h*(-keel c u*l.v z) =
        (spot c u).ruler*(stretch c u*l.v z) := by
      unfold stretch Bench.stretch keel
      field_simp [w.reads.ref.ruler_exact.low.ne_zero]
    have a := w.ray_x.sub_trans d
    rw [e,s,← mul_sub] at a
    zprice [a,w.reads.ref.ruler_exact]

end Load.Sees

namespace Bearing
variable {p q : KV 4} {v w : K} (h : Bearing c u p v)
include h

theorem charge_exact : ExactPrice 0 (long c u p) := by
  dprice c.y.pos [h.charge]

theorem k_exact : ExactPrice 0 (keel c u) := by
  have a := abs_le.mp h.curve
  refine ⟨Price.of_abs_le (show Price 0 2 by zprice []) ?_,
    Low.of_abs_le (show Low 0 (1/2) by zprice []) ?_⟩
  all_goals
    rw [abs_of_pos (by karith [a]),abs_of_pos (by karith [a])]
    karith [a]

variable [MeridianTheory]

theorem exact : ExactPrice 0 (stretch c u) := by
  unfold stretch Bench.stretch
  zprice [h.k_exact,h.ref.h_exact,h.ref.ruler_exact]

theorem tilt :
    Price (2*coarse c) (cross c u p / long c u p - stretch c u*v) := by
  rw [div_sub' h.charge_exact.low.ne_zero,mul_comm (long ..)]
  have e : Price (2*coarse c) (stretch c u*v - stretch c u*v*long c u p) := by
    rw [← mul_one_sub]
    dprice c.y.pos [h.charge,h.exact,h.travel]
  exact ((h.screen.sub_trans e).div h.charge_exact.low).mono (by rw [sub_zero])

open Matrix Geo.Meridian

theorem pair_formula (q) :
    pair c u p q = cross c u p * cross c u q -
      (spot c u).screen p 0 * long c u q - long c u p * (spot c u).screen q 0 := by
  change p ⬝ᵥ ((spot c u).mtx⁻¹ *ᵥ q) = _
  rw [h.ref.frame.g_inv,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  change (spot c u).screen p ⬝ᵥ (nullGram *ᵥ (spot c u).screen q) = _
  have gram (a b : KV 4) (e : a 2 = 0) :
      a ⬝ᵥ (nullGram *ᵥ b) = a 3*b 3 - a 0*b 1 - a 1*b 0 := by
    simp [dotProduct,mulVec,nullGram,Fin.sum_univ_four,e]
    karith
  exact gram _ _ h.axis

theorem lower_arm :
    (spot c u).screen p 0 = (cross c u p)^2 / (2*long c u p) := by
  refine (eq_div_iff (mul_ne_zero two_ne_zero h.charge_exact.low.ne_zero)).mpr ?_
  have e := h.null
  rw [h.pair_formula] at e
  linear_combination -e

variable (g : Bearing c u q w)
include g

theorem exact_pair :
    pair c u p q = -(long c u p * long c u q) *
      (cross c u p / long c u p - cross c u q / long c u q)^2/2 := by
  rw [h.pair_formula,h.lower_arm,g.lower_arm]
  field_simp [h.charge_exact.low.ne_zero,g.charge_exact.low.ne_zero]
  karith

theorem pair_est :
    Price (0.403*c.ω) (pair c u p q + (stretch c u)^2 * (v-w)^2/2) := by
  let x := cross c u p / long c u p - cross c u q / long c u q
  let y := stretch c u * (v-w)
  have d : Price (2*coarse c) (x-y) := by
    unfold x y
    rw [mul_sub,sub_sub_sub_comm]
    exact h.tilt.sub g.tilt
  have t : Price (narrow c) y := by unfold y; zprice [h.exact,h.travel,g.travel]
  rw [h.exact_pair g,← mul_pow]
  change Price _ (_*x^2/2 + y^2/2)
  have a : Price (coarse c) (1-long c u p*long c u q) := by
    rw [← sub_add_sub_cancel 1 (long c u p),← mul_one_sub]
    exact h.charge.sub_symm.add ((h.charge_exact.price.mul g.charge.sub_symm).mono (by simp))
  have b : Price (0.403*c.ω) (y^2-x^2) := by
    rw [sq_sub_sq]
    dprice c.y.pos [t,d]
  rw [show -(long c u p*long c u q)*x^2/2+y^2/2 =
      ((1-long c u p*long c u q)*x^2 + (y^2-x^2))/2 by karith]
  dprice c.y.pos [a,b,t,d]

end Bearing

namespace Load.Sees
variable [MeridianTheory] [ArcTheory] [Short] [PocketTheory]

theorem close_tilt (w : l.Sees k z u) (y : Price c.bellWidth z.2) :
    Price (2*κ*c.ω)
      (cross c u (l.cov z) / long c u (l.cov z) / δ - l.d.stretch*l.u) := by
  rw [div_sub' (mon_pos _).ne']
  have d := w.bearing.tilt
  have e : Price c.bellWidth (stretch c u * l.v z - δ * (l.d.stretch*l.u)) := by
    rw [show stretch c u * l.v z - δ * (l.d.stretch*l.u) =
      stretch c u * z.2 + (stretch c u-l.d.stretch)*(δ*l.u) by
        change _*(δ*l.u + z.2)-_ = _
        karith]
    dprice c.y.pos [w.price_u,y,w.bearing.exact,w.stretch_drift]
  exact (((d.mono (by pay)).sub_trans e).div (ExactPrice.mon _).low).mono (by pay)

end Load.Sees
end Layout

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
