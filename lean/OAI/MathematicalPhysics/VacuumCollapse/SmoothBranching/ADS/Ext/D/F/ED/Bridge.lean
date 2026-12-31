module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice
import Mathlib.Tactic.ScopedNS

/-!
# The E valve and assembly of hard lane inversion

Unlike D, this primitive just operates by depth, but we impose
values at the two cuts. A pin ("seal") amplitude remains at both,
recording the amount we had to change the freely propagated values.

We analyze it also on several overlapping intervals:

* the two "stems", short slabs ending at each cut;
* the high and low tails (before and after this pair of slabs);
* the gaps around each cut.

On a stem the valve is itself a shorter valve with just one pin. On
tails or gaps there are no pins.

Depth runs from high to low.

The local formulae of the valve give zones of dependence in the solved
equation. In each zone we can bootstrap on the prices to pay full
price. For short slabs we need two more passes. One gives the principal
term of the source, recognizing that angular drag is only .205 there.
Another uses improved radial derivatives plus the sparsity of the
principal term. It sharpens that first asymptotic *in one row*.
This gives the required asymptotic of the pin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Bridge
open scoped DPrice

open ZoomCalc T.Glide Spool Set

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Geometry -/

def Interval (S : K → Prop) : Prop :=
  ∀ ⦃x y z⦄, S x → S y → z ∈ uIcc x y → S z

namespace Interval

section
omit [Request] [Design] [Forecast]
variable {S P : K → Prop}

theorem inter (h : Interval S) (k : Interval P) :
    Interval (fun x => S x ∧ P x) :=
  fun _ _ _ a b z => ⟨h a.1 b.1 z, k a.2 b.2 z⟩

theorem of_up (f : ∀ ⦃x z⦄, S x → x ≤ z → S z) : Interval S := by
  intro x y z a b h
  rcases mem_uIcc.mp h with k | k
  · exact f a k.1
  · exact f b k.1

theorem of_down (f : ∀ ⦃x z⦄, S x → z ≤ x → S z) : Interval S := by
  intro x y z a b h
  rcases mem_uIcc.mp h with k | k
  · exact f b k.2
  · exact f a k.2

end

variable (c : Chance)

theorem wire (x) : Interval (c.InHalf x .wire) :=
  of_up (fun _ _ a b => Chance.wire_iff.mpr ((Chance.wire_iff.mp a).larger b))

theorem gate (x) : Interval (c.InHalf x .gate) :=
  of_down (fun _ _ => Below.smaller)

theorem bed : Interval c.Bed :=
  (of_up (fun _ _ => Fuzzy.trans_right)).inter (of_down (fun _ _ => Fuzzy.trans_left))

theorem gap (x) : Interval (c.Gap x) := fun _ _ _ a b z =>
  (wire c x a.inHalf b.inHalf z).gap (gate c x a.inHalf b.inHalf z)

theorem act (r : Road) : Interval r.Act :=
  (bed _).inter (of_up (fun _ _ => Fuzzy.trans_right))

end Interval

variable (f : Gateway) {x y z : K} {s : HalfBelt}

abbrev reach : ℝ := f.c.ω * 0.270

abbrev top : K := mon (reach f)

abbrev head (s) := upper f.road s

abbrev foot (s) := cut f.road s

def Far : K → Prop := f.c.InHalf (head f .wire) .wire

structure Stem (s : HalfBelt) (x : K) : Prop where
  lo : f.c.InHalf (foot f s) .wire x
  hi : f.c.InHalf (head f s) .gate x

theorem act_mid (a : f.Middle x) : f.road.Act x :=
  ⟨a.bed, a.range⟩

theorem step_eq : head f s - foot f s = mon f.c.outletRate := by
  cases s
  · exact add_sub_cancel_left ..
  · exact sub_sub_cancel ..

theorem foot_lt : foot f s < head f s := sub_pos.mp (by rw [step_eq]; exact mon_pos _)

theorem head_stem : Stem f s (head f s) := ⟨.inl (foot_lt f).le, .refl⟩

theorem foot_stem : Stem f s (foot f s) := ⟨.refl, .inl (foot_lt f).le⟩

theorem middle_foot : f.Middle (foot f s) := by
  cases s
  · exact Kiosk.Middle.center _
  · exact f.outlet_middle

theorem stem_interval : Interval (Stem f s) := fun _ _ _ a b z =>
  ⟨Interval.wire _ _ a.lo b.lo z, Interval.gate _ _ a.hi b.hi z⟩

namespace Stem
variable {f} (h : Stem f s x)
include h

theorem half : f.road.InHalf s x := by cases s; exact h.lo; exact h.hi

theorem middle : f.Middle x := by
  apply (middle_foot (s := s) f).step
  have k : f.c.threshold ≤ f.c.gapRate := (f.c.threshold_spread.trans f.c.spread_gap).le
  refine ((Below.mono h.hi k).trans ?_).both ((Chance.wire_iff.mp h.lo).mono k)
  right
  rw [step_eq]
  exact (Price.mon _).mono f.c.threshold_outlet.le

theorem distance (a : Stem f s y) : Price f.c.threshold (x - y) :=
  Price.sub_trans h.middle (Price.sub_symm a.middle)

theorem act : f.road.Act x := act_mid _ h.middle

theorem bed : f.c.Bed x := h.act.1

theorem trim_eq : trim f.c x = 1 := trim.one h.middle.front

end Stem

theorem head_act : f.road.Act (head f s) := (head_stem f).act

theorem stem_zone (v : f.c.Valid) : Zone f (Stem f s) := fun _ _ a b =>
  ⟨b.inHalf v.room (middle_foot f).transverse a.lo,
   b.inHalf v.room (head_stem f).middle.transverse a.hi⟩

theorem far_zone (v : f.c.Valid) : Zone f (Far f) := fun _ _ a b =>
  b.inHalf v.room (head_stem f).middle.transverse a

theorem far_interval : Interval (Far f) := Interval.wire ..

theorem far_head : Far f (head f .wire) := Chance.InHalf.refl

theorem far_high (a : Far f x) : f.center + mon f.c.spreadRate ≤ x := by
  have h : head f .wire - (f.center + mon f.c.spreadRate) =
      mon f.c.outletRate - mon f.c.spreadRate := add_sub_add_left_eq_sub ..
  by_contra! e
  have b : Below f.c.gapRate (head f .wire) _ := (Chance.wire_iff.mp a).larger e.le
  refine Below.low ?_ ?_ (f.c.outlet_spread.trans f.c.spread_gap) b
  · rw [← sub_nonneg, h]
    exact sub_nonneg.mpr (mon_strictAnti.antitone f.c.outlet_spread.le)
  · rw [h]; dprice f.c.y.pos []

theorem far_upper (a : Far f x) : f.center ≤ x :=
  le_trans (le_add_of_nonneg_right (mon_pos _).le) (far_high f a)

theorem far_half (a : Far f x) : f.road.InHalf .wire x := .inl (far_upper f a)

theorem far_act (a : Far f x) (bed : f.c.Bed x) : f.road.Act x :=
  ⟨bed, Fuzzy.trans_right (head_act (s := .gate) f).2 (far_upper f a)⟩

theorem bed_top (a : f.c.Bed x) : x < top f := by
  have p : High (reach f) (2 * f.c.bedTop) := by dprice f.c.y.pos []
  exact (Fuzzy.two_mul a.2 (mon_pos _).le).trans_lt ((le_abs_self _).trans_lt p.abs_lt_mon)

theorem far_top : Far f (top f) := .inl (bed_top f (head_stem f).bed).le

theorem quiet_gate (a : f.road.Quiet x) : f.road.InHalf .gate x :=
  (foot_stem (s := .gate) f).hi.trans a

theorem cover_wire (a : f.road.InHalf .wire x) : Far f x ∨ Stem f .wire x :=
  Chance.InHalf.total.imp_right (fun h => ⟨a, h⟩)

theorem cover_gate (a : f.road.InHalf .gate x) : Stem f .gate x ∨ f.road.Quiet x :=
  Chance.InHalf.total.imp_left (fun h => ⟨h, a⟩)

/-! ## Pins -/

abbrev knot (s) := foot f s + mon f.c.beamWidth

abbrev sw (s) := switch f.road s

theorem one (a : f.c.InHalf (foot f s) .gate x) : sw f s x = 1 := by
  apply veil.one
  have t : knot f s - mon f.c.gapRate - foot f s =
      mon f.c.beamWidth - mon f.c.gapRate := by unfold knot; ring
  exact le_of_not_gt (fun h => Below.low
    (by rw [← sub_nonneg, t]; exact sub_nonneg.mpr (mon_strictAnti f.c.beam_gap).le)
    (by rw [t]; dprice f.c.y.pos []) f.c.beam_gap (Below.smaller a h.le))

theorem zero (a : f.c.InHalf (head f s) .wire x) : sw f s x = 0 := by
  apply veil.zero
  have t : head f s - knot f s = mon f.c.outletRate - mon f.c.beamWidth := by
    rw [← step_eq (s := s)]
    exact sub_add_eq_sub_sub ..
  have k : f.c.outletRate < f.c.beamWidth := by eprice [f.c.y.pos]
  exact le_of_not_gt (fun h => Below.low
    (by rw [← sub_nonneg, t]; exact sub_nonneg.mpr (mon_strictAnti k).le)
    (by rw [t]; dprice f.c.y.pos []) (k.trans f.c.beam_gap)
    ((Chance.wire_iff.mp a).larger h.le))

theorem sw_head : sw f s (head f s) = 0 := zero f .refl

theorem sw_foot : sw f s (foot f s) = 1 := one f .refl

theorem sw_price : Price 0 (sw f s x) := veil.price

theorem sw_high (a : Far f x) :
    sw f .wire x = 0 ∧ sw f .gate x = 0 :=
  ⟨zero f a, zero f (far_half f a)⟩

theorem sw_low (a : f.road.Quiet x) :
    sw f .wire x = 1 ∧ sw f .gate x = 1 :=
  ⟨one f (quiet_gate f a), one f a⟩

theorem sw_lifts : Lifts (sw f s) := veil.lifts

section

variable [ElemTheory]

theorem sw_uniform : Hol (sw f s) (disc f.c.gapRate x) := veil.hol

theorem sw_hol (v : f.c.Valid) :
    Hol (sw f s) (disc (f.c.normalWidth f.center .regular x) x) := by
  by_cases h : f.c.Transverse f.center x
  · exact (sw_uniform f).mono (disc_anti (v.room.gap_glow.le.trans (h.le _)))
  · have a : f.c.InHalf (head f s) .wire x :=
      .inl (le_of_not_ge (fun k => h ((head_stem f).middle.transverse.trans (.inl k))))
    refine (Hol.const 0).congr fun z hz => (zero f ?_).symm
    exact Chance.Radial.inHalf (w := .regular) v.room (mem_disc.mp hz).price
      (head_stem f).middle.transverse a

theorem sw_local : HolAt (sw f s) x := ⟨_, sw_uniform f⟩

variable [ArcTheory]

theorem sw_der : HasDifZ (sw f s) x 1 (rho f.road s x) :=
  (sw_local f).hasDifZ 1

theorem rho_price : Price (-f.c.gapRate) (rho f.road s x) := by
  rw [← zero_sub]
  exact price_difZ (sw_uniform (x := x) f) (fun _ _ => sw_price f) (fun _ ht => by simpa [mem_disc])

theorem rho_hol (v : f.c.Valid) :
    Hol (rho f.road s) (disc (f.c.normalWidth f.center .regular x) x) :=
  (sw_hol f v).hol_difZ_const (WideZ.disc ..) _

variable [TransferTheory] [FilterTheory]

omit [ArcTheory] in
theorem rho_lifts : Lifts (rho f.road s) := by
  have w := (sw_lifts (s := s) f).difZ_local (fun _ _ => ⟨subset_univ _, sw_uniform f⟩)
  have k := w.comp (LiftsOn.id.pair (.const 1) (U := univ)) (fun _ _ => ⟨trivial, trivial⟩)
  exact k

theorem rho_integral [IntegrationTheory] :
    ∫ᶻ x in head f s..foot f s, rho f.road s x = 1 := by
  rw [integralZ_eq_sub ((sw_lifts f).mono (subset_univ _)) ((rho_lifts f).mono (subset_univ _))
    (fun _ _ => sw_der f), sw_foot, sw_head, sub_zero]

end

open Filter in
theorem rho_support (a : rho f.road s x ≠ 0) : f.c.Seal (foot f s) x := by
  by_contra d
  change ¬ f.c.Gap (knot f s) x at d
  have h : ∃ u, sw f s =ᶠ[nhdsZ x] fun _ => u := by
    rcases le_total (knot f s) x with k | k
    · refine ⟨0, ?_⟩
      filter_upwards [disc_mem_nhdsZ f.c.gapRate] with y hy
      exact veil.zero (le_of_not_ge fun e => d ((mem_disc.mp hy).price.sub_symm.of_le
        (sub_nonneg.mpr k) (sub_le_sub_left e _)))
    · refine ⟨1, ?_⟩
      filter_upwards [disc_mem_nhdsZ f.c.gapRate] with y hy
      apply veil.one
      change y ≤ knot f s - mon f.c.gapRate
      by_contra! e
      have p := (Price.mon f.c.gapRate).add (mem_disc.mp hy).price
      exact d (p.of_le (sub_nonneg.mpr k) (by linarith)).sub_symm
  obtain ⟨_, e⟩ := h
  exact a ((difZ_congr e _).trans (difZ_const ..))

/-! ## Primitive -/

def sit (x : K) (u : Slice) : Place := (u.1, x, u.2)

def side (q : Place) : Slice := (q.1, q.2.2)

def walk (x y : K) (g : Tape) (u : Slice) : Amp :=
  ∫ᶻ t in x..y, g (sit t u)

def pin (g : Tape) (a : EndData) : HalfBelt → EndData
  | .wire => a - walk (top f) f.center g
  | .gate => -a - walk f.center f.road.outlet g

def raw (g : Tape) (a : EndData) (x : K) (u : Slice) : Amp :=
  walk (top f) x g u + sw f .wire x • pin f g a .wire u +
    sw f .gate x • pin f g a .gate u

omit [Request] [Design] [Forecast] in
theorem lin_walk : Lin (walk x y) where
  map_add g h := funext fun u =>
    integralZ_add (boxZ x y) (fun t => g (sit t u)) (fun t => h (sit t u))
  map_smul c g := funext fun u =>
    (Total.smul_integral (boxZ x y) c (fun t => g (sit t u))).symm

theorem lin_pin : Lin (Function.uncurry (pin f)) := by
  apply Lin.pi
  rintro (_ | _)
  · exact Lin.snd.sub (lin_walk.comp Lin.fst)
  · exact Lin.snd.neg.sub (lin_walk.comp Lin.fst)

def valve : Valve where
  toFun d q := trim f.c q.2.1 • raw f d.1 d.2 q.2.1 (side q)
  map_add' h k := by
    funext q
    have e := (lin_pin f).map_add h k
    simp only [Function.uncurry, Prod.fst_add, Prod.snd_add] at e
    simp [raw, lin_walk.map_add, e, smul_add]
    abel
  map_smul' c d := by
    funext q
    have e := (lin_pin f).map_smul c d
    simp only [Function.uncurry, Prod.smul_fst, Prod.smul_snd] at e
    simp [raw, lin_walk.map_smul, e, smul_add, smul_comm c]

variable {g : Tape} {a : EndData} {u : Slice} {q : Place}

theorem valve_eq :
    valve f (g, a) q = trim f.c q.2.1 • raw f g a q.2.1 (side q) := rfl

omit [Request] [Design] [Forecast] in
theorem bar_walk : star (walk x y g) = walk x y (star g) :=
  funext fun u => map_integralZ (boxZ x y) (fun t => g (sit t u)) Pit.barV

theorem bar_pin : star (pin f g a) = pin f (star g) (star a) := by
  funext j; cases j <;> simp [pin, bar_walk]

theorem bar : star (valve f (g, a)) = valve f (star g, star a) := by
  funext q
  simp [valve_eq, raw, ← bar_walk, ← bar_pin]

section
omit [Request] [Design] [Forecast]

theorem lift_sit (h : Lifts g) : Lifts (fun t => g (sit t u)) :=
  h.comp ((LiftsOn.const _).pair (.pair .id (.const _))) (mapsTo_univ ..)

theorem walk_zero (h : ∀ t ∈ uIcc x y, g (sit t u) = 0) :
    walk x y g u = 0 := by
  rw [walk, integralZ_congr' (g := fun _ => 0) (by rw [boxZ_set_k]; exact h)]
  exact integralZ_zero _

variable [IntegrationTheory]

theorem walk_add (h : Lifts g) (x y z u) :
    walk x y g u + walk y z g u = walk x z g u :=
  boxZ_add_k ((lift_sit h).mono (subset_univ _))

theorem walk_self (h : Lifts g) : walk x x g u = 0 :=
  add_left_cancel ((walk_add h x x x u).trans (add_zero _).symm)

theorem walk_split (h : Lifts g) (z) :
    walk x y g u = walk x z g u + walk z y g u :=
  (walk_add h ..).symm

variable [GenericAPI.BoundTheory]

theorem price_row (h : Lifts g) {p r} (d : Price r (y - x)) {j}
    (b : ∀ t ∈ uIcc x y, Price (p - r) (g (sit t u) j)) :
    Price p (walk x y g u j) := by
  have k : Price r (boxZ x y).mass := by simpa [boxZ_mass]
  have pr := price_integralZ_finite k
    (((lift_sit (u := u) h).apply j).mono (subset_univ _)) (by rw [boxZ_set_k]; exact b)
  let L : Amp →ₗ[K] KC := LinearMap.proj j
  change Price _ (L (walk x y g u))
  rw [walk, map_integralZ]
  exact pr.mono (by linarith)

theorem price_walk (h : Lifts g) {p r} (d : Price r (y - x))
    (b : ∀ t ∈ uIcc x y, Price (p - r) (g (sit t u))) :
    Price p (walk x y g u) :=
  fun j => price_row h d (fun t ht => b t ht j)

end

/-! ## Local formulae -/

def goal (a : EndData) : HalfBelt → EndData
  | .wire => a
  | .gate => 0

variable [IntegrationTheory]

theorem gate (h : Lifts g) (b : f.road.InHalf .gate x) :
    raw f g a x u = a u + walk f.center x g u + sw f .gate x • pin f g a .gate u := by
  rw [raw, one f (s := .wire) b, one_smul, walk_split h f.center]
  rw [pin, Pi.sub_apply]
  abel

theorem gap (h : Lifts g) (b : f.c.Gap f.center x) :
    raw f g a x u = a u + walk f.center x g u := by
  rw [gate f h b.inHalf, zero f (s := .gate) b.inHalf, zero_smul, add_zero]

theorem quiet (h : Lifts g) (b : f.road.Quiet x) :
    raw f g a x u = walk f.road.outlet x g u := by
  rw [gate f h (quiet_gate f b), one f (s := .gate) b, one_smul,
    walk_split h f.road.outlet, pin, Pi.sub_apply, Pi.neg_apply]
  abel

omit [IntegrationTheory] in
theorem far (b : Far f x) : raw f g a x u = walk (top f) x g u := by
  rw [raw, (sw_high f b).1, (sw_high f b).2]; simp

omit [IntegrationTheory] in
theorem mid (b : f.Middle x) : valve f (g, a) (sit x u) = raw f g a x u := by
  change trim f.c x • raw f g a x u = _
  rw [trim.one b.front, one_smul]

theorem center (h : Lifts g) : valve f (g, a) (sit f.center u) = a u := by
  rw [mid f (Kiosk.Middle.center _), gap f h .refl, walk_self h, add_zero]

theorem foot_valve (h : Lifts g) : valve f (g, a) (sit (foot f s) u) = goal a s u := by
  cases s
  · exact center f h
  · rw [mid f (middle_foot f), quiet (x := foot f .gate) f h (Chance.InHalf.refl)]
    exact walk_self h

theorem stem (h : Lifts g) (b : Stem f s x) :
    valve f (g, a) (sit x u) = valve f (g, a) (sit (head f s) u) +
      walk (head f s) x g u + sw f s x • pin f g a s u := by
  rw [mid f b.middle]
  cases s
  · rw [mid f (head_stem f).middle, far f (far_head f)]
    rw [raw, zero f (s := .gate) b.half, zero_smul, add_zero, walk_split h (head f .wire)]
  · rw [gate f h b.half]
    rw [show head f .gate = f.center from rfl, center f h]

theorem route (h : Lifts g) :
    pin f g a s u = goal a s u - valve f (g, a) (sit (head f s) u) -
      walk (head f s) (foot f s) g u := by
  rw [← foot_valve f h, stem f h (foot_stem f), sw_foot, one_smul]
  abel

/-! ## Transport and liftability -/

theorem radial [ArcTheory] [ElemTheory] (v : f.c.Valid) (h : Lifts g) (fr : f.c.FrontRow x) :
    HasDifZ (fun t => valve f (g, a) (sit t u)) x 1
      (g (sit x u) + rho f.road .wire x • pin f g a .wire u +
        rho f.road .gate x • pin f g a .gate u) := by
  have d : HasDifZ (fun t => walk (top f) t g u) x 1 (g (sit x u)) :=
    hasDifZ_primitive (lift_sit h) (subset_univ _) .univ
  have e (s) : HasDifZ (fun t => sw f s t • pin f g a s u) x 1
      (rho f.road s x • pin f g a s u) := by
    simpa using (sw_der f (x := x) (s := s)).smul (HasDifZ.const (pin f g a s u))
  apply ((d.add (e .wire)).add (e .gate)).congr
  filter_upwards [disc_mem_nhdsZ (f.c.normalWidth f.center .glow x)] with z hz
  change raw f g a z u = trim f.c z • raw f g a z u
  rw [trim.one (Zone.front v fr (mem_disc.mp hz).price), one_smul]

section

variable {T R : Type} [Reps T R]
variable {G : T → Tape} {A : T → EndData}
    (hg : Lifts (Function.uncurry G)) (ha : Lifts (Function.uncurry A))

omit [Request] [Design] [Forecast] in
theorem walk_lifts (kg : Lifts (Function.uncurry G)) {X Y : T → K} {u : T → Slice}
    (hx : Lifts X) (hy : Lifts Y) (hu : Lifts u) :
    Lifts (fun t => walk (X t) (Y t) (G t) (u t)) := by
  have b := hu.comp (.fst .id) (U := (univ : Set (T × K))) (mapsTo_univ ..)
  have c := kg.comp (LiftsOn.id.fst.pair (b.fst.pair (.pair (.snd .id) b.snd))) (mapsTo_univ ..)
  exact liftsOn_boxZ hx hy (c.mono (subset_univ _))

include hg ha

theorem pin_lifts :
    Lifts (fun z : T × Slice => pin f (G z.1) (A z.1) s z.2) := by
  have w : Lifts (Function.uncurry (fun z : T × Slice => G z.1)) :=
    hg.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (mapsTo_univ ..)
  cases s
  · exact ha.sub (walk_lifts w (.const (top f)) (.const f.center) (.snd .id))
  · exact ha.neg.sub (walk_lifts w (.const f.center) (.const f.road.outlet) (.snd .id))

theorem valve_lifts : Lifts (fun z : T × Place => valve f (G z.1, A z.1) z.2) := by
  simp only [valve_eq, raw]
  have v : Lifts (Function.uncurry (fun z : T × Place => G z.1)) :=
    hg.comp (LiftsOn.id.fst.fst.pair (.snd .id)) (mapsTo_univ ..)
  have m := LiftsOn.id (U := (univ : Set (T × Place)))
  have x := m.snd.snd.fst
  have u := m.snd.fst.pair m.snd.snd.snd
  have w (s) := ((sw_lifts (s := s) f).comp x (mapsTo_univ ..)).smul
    ((pin_lifts (s := s) f hg ha).comp (m.fst.pair u) (mapsTo_univ ..))
  exact (trim.lifts.comp x (mapsTo_univ ..)).smul
    (((walk_lifts v (.const (top f)) x u).add (w .wire)).add (w .gate))

end

/-! ## Regularity and support of traces -/
end Bridge
end
section
namespace Bridge

open ZoomCalc T.Glide Spool Set
variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {n : ℕ} {ℓ : f.register.Label} {a b : EndData} {q : Place}
  {u : Slice} {x y : K} {s : HalfBelt}

abbrev profile (f : Gateway) (u : Slice) :=
  disc f.c.η u.1 ×ˢ disc f.c.yCore u.2

structure Trace (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (a : EndData) : Prop where
  all {u : Slice} : a u ≠ 0 → ∀ x, f.road.LiveAt n ℓ u.1.1 x u.2
  period {p : Pair} {y : K} : f.c.Loop p → f.c.DeckY y → ∀ u, a (u + (p, y)) = a u
  hol (u : Slice) : Hol a (profile f u)

namespace Trace

theorem zero : Trace f n ℓ 0 :=
  ⟨fun h => (h rfl).elim, fun _ _ _ => rfl, fun _ => .const _⟩

theorem sub (h : Trace f n ℓ a) (k : Trace f n ℓ b) : Trace f n ℓ (a - b) where
  all {u} m := by
    by_cases s : a u = 0
    · exact k.all (by simpa [s] using m)
    · exact h.all s
  period p d u := by simp [h.period p d, k.period p d]
  hol u := (h.hol u).sub (k.hol u)

theorem neg (h : Trace f n ℓ a) : Trace f n ℓ (-a) := by simpa using zero.sub h

theorem hol_side (h : Trace f n ℓ a) :
    Hol (fun z => a (side z)) (f.road.hood .regular q) :=
  fun _ k m => h.hol (side q) (k.fst.pair k.snd.snd) (fun _ t =>
    ⟨(m t).1, disc_anti (f.c.yCore_le ..) (m t).2.2⟩)

theorem ends (h : Trace f n ℓ a) (e : ℓ.PureE) : EndE f.road ℓ a where
  trace {i k} nz b := by
    subst ℓ
    refine ⟨fun d => (h.all d 0).inner ?_, fun p y => h.hol (p, y), h.period⟩
    rw [Road.code_note]; simpa
  quiet g := (g e).elim

end Trace

theorem live_note {i : f.Carrier} {k : ℤ} (allowed : f.pay.Allowed n (.note i k))
    {t : K} (h : (f.front i).Inner f.c (t, y)) :
    f.road.LiveAt n (.note i k) t x y where
  toAllowed := allowed
  inner ne := by
    rw [Road.code_note, Register.Label.E_note] at ne
    exact (Finsupp.single_apply_ne_zero.mp ne).1 ▸ h
  outer ne := by
    rw [Register.Label.E_note] at ne
    exact (Finsupp.single_apply_ne_zero.mp ne).1 ▸ h.outer
  tube := by simp
  coupon := by simp
  halo := by simp

theorem trace (e : ℓ.PureE) (allow : f.pay.Allowed n ℓ)
    (h : ∀ {i k}, k ≠ 0 → ℓ = .note i k → f.road.TraceAt i a) :
    Trace f n ℓ a := by
  obtain ⟨_, _, nz, rfl⟩ := e
  have k := h nz rfl
  exact ⟨fun d _ => live_note allow (k.inner d), k.period, fun _ => k.hol ..⟩

theorem all (e : ℓ.PureE) {t z : K} (h : f.road.LiveAt n ℓ t x z) :
    f.road.LiveAt n ℓ t y z := by
  obtain ⟨_, _, nz, rfl⟩ := e
  exact live_note h.toAllowed (h.inner (by rw [Road.code_note]; simpa))

/-- Primitive input/output shape (at E). -/
structure Shape (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (g : Tape) : Prop where
  lane : f.road.LaneAt n ℓ .regular g
  hol (q : Place) : Hol g (f.road.hood .regular q)
  lifts : Lifts g
  pure : ℓ.PureE

namespace Shape

variable {g : Tape} (h : Shape f n ℓ g)
include h

theorem period {p z} (l : f.c.Loop p) (d : f.c.DeckY z) (u : Slice) :
    walk x y g (u + (p, z)) = walk x y g u := by
  apply integralZ_congr'
  intro t _
  simpa [sit] using h.lane.period l d (sit t u)

theorem live (b : walk x y g u ≠ 0) (z) :
    f.road.LiveAt n ℓ u.1.1 z u.2 := by
  by_contra k
  exact b (walk_zero fun _ _ => by
    by_contra d
    exact k (all h.pure (h.lane.live d)))

variable [IntegrationTheory]

theorem hol_walk {r} (w : ∀ z ∈ uIcc x y, f.c.yWidth f.center z ≤ r) :
    Hol (walk x y g) (disc f.c.η u.1 ×ˢ disc r u.2) := by
  intro p a m
  refine arc_integralZ_finite ?_ (fun _ _ => (lift_sit h.lifts).mono (subset_univ _))
  intro z hz
  rw [boxZ_set_k] at hz
  exact h.hol (sit z u) (a.fst.pair ((Arc.const z).pair a.snd))
    (fun _ t => ⟨(m t).1, mem_disc_self .., disc_anti (w z hz) (m t).2⟩)

theorem trace (mid : f.Middle y) (k : y ≤ x) :
    Trace f n ℓ (walk x y g) where
  period := h.period
  all b := h.live b
  hol _ := h.hol_walk fun z hz => by
    rw [uIcc_of_ge k] at hz
    exact (Chance.yWidth_eq ((Below.larger (.inr (Price.sub_symm mid))) hz.1)).le

theorem pin_trace (b : Trace f n ℓ a) : Trace f n ℓ (pin f g a s) := by
  cases s
  · exact b.sub (h.trace (middle_foot (s := .wire) f)
      (bed_top f (foot_stem (s := .wire) f).bed).le)
  · exact b.neg.sub (h.trace (middle_foot (s := .gate) f) (foot_lt (s := .gate) f).le)

theorem arc_close {p : K → Place} (a : Arc p)
    (m : MapsTo p delta (f.road.hood .regular q)) :
    Arc (fun t => walk q.2.1 (p t).2.1 g (side (p t))) := by
  refine arc_boxZ (.const _) a.snd.fst
    (fun _ _ => (lift_sit h.lifts).mono (subset_univ _)) ?_
  intro r hr
  have pr : Price 0 r := Price.one.of_le (unitZ_set_k ▸ hr).1 (unitZ_set_k ▸ hr).2
  have eqb (x y : K) : Cart.boxMap x y r = x + (y - x) * r := Cart.coord_boxMap x y r ()
  simp_rw [eqb]
  refine h.hol q (a.fst.pair (((Arc.const _).add
      ((a.snd.fst.sub (.const _)).mul (.const r))).pair a.snd.snd)) ?_
  intro t ht
  refine ⟨(m ht).1, ?_, (m ht).2.2⟩
  simp only [sit, mem_disc, add_sub_cancel_left]
  exact ((mem_disc.mp (m ht).2.1).mul_price pr).mono (add_zero _).ge

theorem arc_full (b : f.c.Bed q.2.1) {p : K → Place}
    (a : Arc p) (m : MapsTo p delta (f.road.hood .regular q)) :
    Arc (fun t => walk (top f) (p t).2.1 g (side (p t))) := by
  conv => arg 1; ext t; rw [walk_split h.lifts q.2.1]
  refine Arc.add (h.hol_walk (u := side q)
    (r := f.c.yWidth f.center q.2.1) ?_ (a.fst.pair a.snd.snd)
    (fun _ t => ⟨(m t).1, (m t).2.2⟩)) (h.arc_close a m)
  intro z hz
  rw [uIcc_of_ge (bed_top f b).le] at hz
  exact sub_le_sub_left (f.c.turn_mono _ (.inl hz.1)) _

omit [IntegrationTheory] in
theorem bed (a : EndData) (d : valve f (g, a) q ≠ 0) :
    f.c.Bed q.2.1 := by
  rw [valve_eq] at d
  refine ⟨trim.bottom (by intro k; exact d (by rw [k, zero_smul])), ?_⟩
  by_contra k
  have m : Far f q.2.1 :=
    .inl (le_of_not_ge (fun e => k (Fuzzy.trans_left (head_stem f).bed.2 e)))
  apply d
  rw [far f m, walk_zero, smul_zero]
  intro t ht
  by_contra p
  have b : f.c.Bed t := h.lane.bed p
  rcases mem_uIcc.mp ht with r | r
  · exact (bed_top f b).not_ge r.1
  · exact k (Fuzzy.trans_left b.2 r.1)

theorem output [ElemTheory] (v : f.c.Valid) (b : Trace f n ℓ a) :
    f.road.LaneAt n ℓ .regular (valve f (g, a)) where
  bed := h.bed _
  live {p x y} d := by
    by_contra k
    have z (s) : pin f g a s (p, y) = 0 :=
      of_not_not fun e => k ((h.pin_trace b).all e x)
    have w : walk (top f) x g (p, y) = 0 :=
      of_not_not fun e => k (h.live e x)
    exact d (by simp [valve_eq, raw, side, z, w])
  hol {z} bed p k m := by
    simp only [valve_eq, raw]
    have w : MapsTo (fun t => (p t).2.1) delta
        (disc (f.c.normalWidth f.center .regular z.2.1) z.2.1) :=
      fun _ a => (m a).2.1
    have c (s) := ((sw_hol (s := s) f v) k.snd.fst w).smul
      ((h.pin_trace (s := s) b).hol_side k m)
    exact (trim.hol v _ _ k.snd.fst w).smul (((h.arc_full bed k m).add (c _)).add (c _))
  period loop deck z := by
    simp only [valve_eq, raw]
    rw [show side (z + (_, 0, _)) = side z + (_, _) from rfl, Prod.snd_add, Prod.fst_add, add_zero,
      (h.pin_trace b).period loop deck, (h.pin_trace b).period loop deck, h.period loop deck]

variable [GenericAPI.BoundTheory]

theorem price {p} (r : Price (p - reach f) g) (s : Price p a) :
    Price p (valve f (g, a)) := by
  intro q
  by_cases b : valve f (g, a) q = 0
  · rw [b]; exact .zero
  let u := side q
  have w {x y} (hx : Price (reach f) x) (hy : Price (reach f) y) :
      Price p (walk x y g u) := price_walk h.lifts (hy.sub hx) (fun _ _ => r _)
  have pt : Price (reach f) (top f) := .mon _
  have pc := (foot_stem (s := .wire) f).bed.price
  have po := (foot_stem (s := .gate) f).bed.price
  have m (j) : Price p (pin f g a j u) := by
    cases j
    · exact (s u).sub (w pt pc)
    · exact (s u).neg.sub (w pc po)
  rw [valve_eq, raw]
  exact (trim.price.smul (((w pt (h.bed a b).price).add
    (((sw_price f).smul (m _)).mono (zero_add _).ge)).add
    (((sw_price f).smul (m _)).mono (zero_add _).ge))).mono (zero_add _).ge

end Shape

/-! ## Echoing the seal -/

def burst (f : Gateway) (s : HalfBelt) (a : EndData) (q : Place) : Amp :=
  rho f.road s q.2.1 • a (side q)

theorem burst_lin : Lin (burst f s) where
  map_add _ _ := funext fun _ => smul_add ..
  map_smul c _ := funext fun _ => smul_comm _ c _

theorem burst_source (h : burst f s a q ≠ 0) :
    f.c.Seal (foot f s) q.2.1 ∧ a (side q) ≠ 0 := by
  refine ⟨rho_support f (fun k => ?_), fun k => ?_⟩ <;> exact h (by simp [burst, k])

theorem Trace.burst_lane [ElemTheory] [ArcTheory] (h : Trace f n ℓ a) (v : f.c.Valid) :
    f.road.LaneAt n ℓ .regular (burst f s a) where
  bed k := ((middle_foot f).of_seal (burst_source k).1).bed
  live k := h.all (burst_source k).2 _
  period loop deck z := by
    simp only [burst, Prod.snd_add, Prod.fst_add, add_zero]
    rw [show side (z + (_, 0, _)) = side z + (_, _) from rfl, h.period loop deck]
  hol _ _ k m := (rho_hol f v k.snd.fst (fun _ t => (m t).2.1)).smul (h.hol_side k m)

theorem echo_eq (Λp) :
    echo f.road ℓ s a = (red f.road Λp ℓ).feed (burst f s a) := rfl

theorem echo_source (h : echo f.road ℓ s a q ≠ 0) : burst f s a q ≠ 0 := by
  rw [echo_eq 0, Motor.feed] at h
  intro k
  apply h
  rw [k]
  exact congrFun (red f.road 0 ℓ).lin_feed.map_zero q

theorem echo_lin : Lin (echo f.road ℓ s) :=
  (red f.road 0 ℓ).lin_feed.comp burst_lin

theorem echo_bar :
    echo f.road (-ℓ) s (star a) = barLane (echo f.road ℓ s a) := by
  rw [echo_eq 0, echo_eq 0, (red_bars (r := f.road) (Λp := 0) (by simp) ℓ).feed]
  congr 1
  funext z
  simp [burst]

structure Sound (f : Gateway) (n : ℕ) (ℓ : f.register.Label) (s : HalfBelt) (a : EndData) :
    Prop where
  lane : f.road.LaneAt n ℓ .regular (echo f.road ℓ s a)
  symm (q : Place) : (echo f.road ℓ s a q).IsSymm
  price {p} : Earn p a → Earn (p - 2 * f.c.ω) (echo f.road ℓ s a)

variable [ElemTheory] [ArcTheory] [Geo.MeridianTheory] [TransferTheory] [FilterTheory] [SW.Theory]

private theorem ring_family (v : Kit f 0)
    {T R : Type} [Reps T R] {U : Set T} (d : Program f T)
    (h : ∀ t, (d.label t).PureE)
    (l : LiftsOn d.label U)
    {A : T → EndData} (b : ∀ t, Trace f d.n (d.label t) (A t))
    (k : LiftsOn (Function.uncurry A) (U ×ˢ univ)) :
    LiftsOn (fun z => echo f.road (d.label z.1) s (A z.1) z.2) (U ×ˢ univ) ∧
      ∀ t, Sound f d.n (d.label t) s (A t) := by
  let w := { d.bare.hall with scope := U }
  have e := v.red_from w l (fun _ c => c) h
  have lan (t) := (b t).burst_lane (s := s) v.valid
  have lit : w.mesh.Lit (fun t => burst f s (A t)) := by
    refine Venue.lit ?_ (fun _ _ a => a.elim) ?_ ?_ ?_
    · intro t z live j c
      cases j
      · exact (lan t).hol live.bed
      · exact c.1.elim
    · refine ((rho_lifts f).comp (.fst (.snd (.snd .id))) (mapsTo_univ ..)).smul ?_
      exact k.comp (LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair LiftsOn.id.snd.snd.snd))
        (fun _ h => ⟨h.1, trivial⟩)
    · rintro t z _ _ _ (⟨c, d⟩ | h)
      · exact (lan t).period c d z
      · exact h.1.1.elim
    · exact fun t _ k => ⟨(lan t).bed k, (lan t).live k, trivial⟩
  have clean : w.mesh.Lit (fun t => echo f.road (d.label t) s (A t)) := e.feed lit
  refine ⟨clean.lifts, fun t => ⟨clean.lane (fun _ => trivial), fun q => ?_, ?_⟩⟩
  · by_cases z : w.Live t q
    · have r := e.local_pure z
      exact (r.gram.slice_feed r.back _ _).1
    · rw [clean.blank z]
      exact Matrix.isSymm_zero
  · intro p k q
    by_cases z : w.Live t q
    · have r := e.local_pure z
      have pb : Price (-f.c.gapRate + p) (burst f s (A t) q) := (rho_price f).smul (k _)
      exact (Pit.price_feed r.gain r.met r.inv r.frame r.direction pb).mono
        (by change _ ≤ -f.c.ω - _ + _; eprice [f.c.y.pos])
    · rw [clean.blank z]; exact .zero

private theorem sound (v : Kit f 0) (c : n ≤ f.c.wall) (i : f.pay.Allowed n ℓ)
    (b : EndE f.road ℓ a) : Sound f n ℓ s a := by
  by_cases h : ℓ.PureE
  · exact (ring_family v (T := K) (U := ∅) ⟨n, fun _ => ℓ, c, v.valid, v.won⟩
      (fun _ => h) (.const _) (A := fun _ => a) (fun _ => trace h i b.trace)
      (.vac (fun _ h => h.1))).2 0
  · rw [b.quiet h]
    refine ⟨?_, ?_, ?_⟩
    · rw [echo_zero]
      exact ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ => .const _, fun _ _ _ => rfl⟩
    · rw [echo_zero]; exact fun _ => Matrix.isSymm_zero
    · rw [echo_zero]; exact fun _ _ => Price.zero

theorem rings [IntegrationTheory] (v : Kit f 0) : Rings f.road where
  rho_lifts _ := rho_lifts f
  rho_price _ _ := rho_price f
  rho_support _ _ := rho_support f
  rho_integral _ := rho_integral f
  bar _ _ _ := echo_bar
  linear _ _ := echo_lin
  support _ _ _ _ h := (burst_source (echo_source h)).1
  lane c i b _ := ⟨(sound v c i b).lane, (sound v c i b).symm⟩
  price i b k _ := (sound v le_rfl i b).price k
  family {T _} _ {U L A} i b l k j := by
    refine l.label_pureE.split_pair ?_ ?_
    · let S := {t ∈ U | (L t).PureE}
      let := Reps.subtype (· ∈ S)
      let d : Program f S := ⟨_, fun t => L t, le_rfl, v.valid, v.won⟩
      have a : Lifts d.label := lifts_part.mpr (l.mono (fun _ h => h.1))
      have p : Lifts (fun z : S × Slice => A z.1 z.2) :=
        lifts_part_pair.mpr (k.mono (fun _ h => ⟨h.1.1, trivial⟩))
      have m := (ring_family v (s := j) d (fun t => t.property.2) a
        (A := fun t => A t)
        (fun t => trace t.property.2 (i t t.property.1) (b t t.property.1).trace)
        (p.mono (subset_univ _))).1
      exact lifts_part_pair.mp (m.mono (fun _ _ => ⟨trivial, trivial⟩))
    · exact (LiftsOn.const 0).congr fun z hz => by rw [(b _ hz.1.1).quiet hz.1.2, echo_zero]; rfl

end Bridge
end

section

open ZoomCalc T.Glide Spool Bridge Set
variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {Λp : KC}

/-! ## Running the engine -/

def scarlet (f : Gateway) (Λp : KC) : Slate f.road where
  solve ℓ :=
    let m := red f.road Λp ℓ
    let h := m.lin_run (Bridge.valve f)
    let g := m.lin_source.comp (h.pair Lin.fst)
    Lin.pair h ((lin_pin f).comp (g.pair Lin.snd)) |>.mk'

open scoped ComplexConjugate in
theorem scarlet_real (k : conj Λp = Λp) :
    (scarlet f Λp).Real := by
  intro ℓ b a
  have p := red_bars k (r := f.road) ℓ
  have h := p.run _ (fun _ _ => Bridge.bar f) b a
  refine Prod.ext h.symm ?_
  let play (l : f.register.Label) (x y) := (red f.road Λp l).run (Bridge.valve f) (x, y)
  let g (l : f.register.Label) (x y) := (red f.road Λp l).source (play l x y) x
  have k : star (g ℓ b a) = g (-ℓ) (barLane b) (star a) := by
    unfold g play
    rw [p.source, h]
  change pin f (g (-ℓ) (barLane b) (star a)) (star a) = star (pin f (g ℓ b a) a)
  rw [bar_pin, k]

variable {T R : Type} [Reps T R]

abbrev Team.current (d : Team f T) (Λp : KC) (t : T) : Motor f.c :=
  red f.road Λp (d.label t)

section

variable [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

omit [ArcTheory] in
private theorem flow (d : Team f T) (e : ∀ t, (d.label t).PureE)
    {a} (k : ∀ t, Trace f d.n (d.label t) (a t)) (l : Lifts (Function.uncurry a)) :
    Flow f.c d.gig.M (fun _ => Bridge.valve f) (drag f.c false) a := by
  have s {g} (h : d.gig.M.Lit g) (t) : Shape f d.n (d.label t) (g t) :=
    ⟨h.lane (fun _ => trivial), h.regular t, Gig.lift h t, e t⟩
  exact {
    clean h := Gig.flat_lit (d.flat e) (fun t => (s h t).output d.valid (k t))
      (valve_lifts f (Gig.lifts h) l)
    price h g b := (s h _).price (g.mono (by unfold reach drag; linarith only [pos f.c])) b
  }

variable [Bare.Theory] [SW.Theory] [TransferTheory] [FilterTheory] [Geo.MeridianTheory]

theorem play_red (v : Kit f Λp) (d : Team f T) (e : ∀ t, (d.label t).PureE) :
    Running d.gig.M (d.current Λp) (fun _ => Bridge.valve f) d.b d.a
      (fun t => (d.current Λp t).run (Bridge.valve f) (d.b t, d.a t)) := by
  have m := v.red_engine d.gig d.labels e
  exact m.solve m.whole d.lit
    (flow d e (fun t => trace (e t) (d.input t).allowed (d.input t).trace) d.lift_a)
    (flow d e (fun _ => Trace.zero) (.const 0)) d.rich

end

structure Session (f : Gateway) (T : Type) {R : Type} [Reps T R] where
  d : Team f T
  Λ : KC
  note (t : T) : (d.label t).PureE
  H : T → Lane
  acts : Running d.gig.M (d.current Λ) (fun _ => Bridge.valve f) d.b d.a H

/-- One instance of a session. -/
structure Scene (f : Gateway) (T : Type) {R : Type} [Reps T R]
    extends Session f T where
  t : T

def Session.scene (s : Session f T) (t : T) : Scene f T :=
  ⟨s, t⟩

namespace Scene

variable (s : Scene f T) {q : Place}
abbrev label := s.d.label s.t

abbrev b := s.d.b s.t

abbrev a := s.d.a s.t

abbrev h := s.H s.t

abbrev m := s.d.current s.Λ s.t

abbrev g := s.m.source s.h s.b

abbrev y := s.m.read s.h

abbrev z := pin f s.g s.a

abbrev c := s.m.chamber s.h s.b

abbrev J := s.m.ears s.b

abbrev live := s.d.gig.hall.Live s.t

theorem base : Trace f s.d.n s.label s.a :=
  trace (s.note s.t) (s.d.input s.t).allowed (s.d.input s.t).trace

theorem m_pure (a : s.live q) : s.m.PureAt q := s.acts.local_pure a

variable [ArcTheory]

theorem hol_y (r) : Hol s.y (f.road.hood .regular r) :=
  s.acts.read.regular s.t r

section
variable [SW.Theory]

theorem y_eq : s.y = Bridge.valve f (s.g, s.a) := s.acts.read_eq _

theorem h_eq : s.h = s.c + s.m.write s.y := s.acts.split _

end
variable [Bare.Theory] [TransferTheory] [FilterTheory]

theorem lift_g : Lifts s.g := Gig.lift s.acts.source _

theorem shape : Shape f s.d.n s.label s.g :=
  ⟨s.acts.source.lane (fun _ => trivial), s.acts.source.regular s.t, s.lift_g, s.note _⟩

variable [IntegrationTheory]

theorem trace_z (j) : Trace f s.d.n s.label (s.z j) := s.shape.pin_trace s.base

variable [SW.Theory]

theorem center_trace (u) : s.y (sit f.center u) = s.a u := by
  rw [s.y_eq]
  exact Bridge.center f s.lift_g

variable [ElemTheory]

theorem dp (fr : f.c.FrontRow q.2.1) :
    f.c.dp 2 s.y q = s.g q + burst f .wire (s.z .wire) q + burst f .gate (s.z .gate) q := by
  rw [Chance.dp, s.y_eq]
  rcases q with ⟨p, x, v⟩
  apply HasDifZ.difZ
  rw [Chance.velocity_eq]
  have d := Bridge.radial (x := x) (u := (p, v)) (a := s.a) f s.d.valid s.lift_g fr
  simpa [HasDifZ, sit, burst, side, z] using! d

theorem test (fr : f.c.FrontRow q.2.1) :
    (s.m.G q).test (f.c.lin s.Λ s.m.p s.h q + s.b q -
      ∑ j, echo f.road s.label j (s.z j) q) = 0 := by
  rw [show (Finset.univ : Finset HalfBelt) = {.wire, .gate} by ext i; cases i <;> simp,
    Finset.sum_pair (by decide)]
  by_cases a : s.live q
  · change (s.m.G q).test (_ - (s.m.feed (burst _ _ _) q + s.m.feed (burst _ _ _) q)) = 0
    rw [← Pi.add_apply (s.m.feed _), ← s.m.lin_feed.map_add]
    apply s.acts.test a
    have v : s.m.speed q 2 = 1 := div_self (s.m_pure a).fast.ne_zero
    have k : HolAt s.y q := ⟨_, (s.acts.read.vis.hol a)⟩
    change s.m.wind s.y q = s.g q + _
    rw [Motor.wind, v, ite_eq_right (show s.m.side ≠ true from Bool.false_ne_true), one_smul, add_zero,
      diff_eq k, s.dp fr, Pi.add_apply, add_assoc]
  · have e (j) : echo f.road s.label j (s.z j) q = 0 := by
      by_contra k
      have m := echo_source k
      have lan := (s.trace_z j).burst_lane (s := j) s.d.valid
      exact a ⟨lan.bed m, lan.live m, trivial⟩
    have l : f.c.lin s.Λ s.m.p s.h q = 0 := lin_blank s.m s.acts.clean a
    have b : s.b q = 0 := s.acts.b_lit.blank a
    simp [l, b, e, Gauge.test, SW.test, SW.symm]

end Scene

theorem Session.lifts [ArcTheory] [TransferTheory] [FilterTheory] [Bare.Theory]
    [IntegrationTheory] (s : Session f T) (j) :
    Lifts (fun z : T × Slice => (s.scene z.1).z j z.2) :=
  pin_lifts f (Gig.lifts s.acts.source) s.d.lift_a

end

/-! ## Pricing -/

open ZoomCalc T.Glide Spool Bridge Set
variable [Request] [Design] [Forecast] [Zoom]
variable {f : Gateway} {q : Place} {u : Slice} {x X : K} {j : HalfBelt} {U : K → Prop} {p r : ℝ}

section
omit [Request] [Design] [Forecast]
variable {A : Type} [Prices A] {g : Place → A}

theorem Cheap.mono (h : Cheap p g U) (b : r ≤ p) : Cheap r g U :=
  fun _ x => (h _ x).mono b

theorem Cheap.paid (h : Cheap p g U) : Paid (area U) p g := h

end

theorem Cheap.hood {A : Type} [Prices A] {g : Place → A} (h : Cheap p g U)
    (z : Zone f U) (a : U q.2.1) :
    Paid (f.road.hood .regular q) p g :=
  fun _ y => h _ (z.hood a y)

/-! ## Some geometry -/
private theorem gap_mid (h : f.c.Gap f.center x) : f.Middle x :=
  Price.mono h (f.c.threshold_spread.trans f.c.spread_gap).le

theorem Zone.eventually (z : Zone f U) (a : U x) : ∀ᶠ y in nhdsZ x, U y := by
  filter_upwards [disc_mem_nhdsZ (f.c.normalWidth f.center .glow x)] with y hy
  exact z a (mem_disc.mp hy).price

open Filter in
private theorem burst_sum (v : f.c.Valid) (a : f.road.InHalf j q.2.1)
    (z : HalfBelt → EndData) :
    burst f .wire (z .wire) q + burst f .gate (z .gate) q = burst f j (z j) q := by
  have blank {k : HalfBelt} {t : K} (e : sw f k =ᶠ[nhdsZ q.2.1] fun _ => t) :
      burst f k (z k) q = 0 := by
    have m : rho f.road k q.2.1 = 0 := (difZ_congr e 1).trans (difZ_const ..)
    rw [burst, m, zero_smul]
  have ev := (Zone.half v j).eventually a
  cases j
  · rw [blank (k := .gate) (ev.mono fun _ h => Bridge.zero f h), add_zero]
  · rw [blank (k := .wire) (ev.mono fun _ h => Bridge.one f h), zero_add]

/-! ## Zone estimates -/

variable {T R : Type} [Reps T R]

namespace Scene

variable (s : Scene f T) [ArcTheory]

theorem box (l : s.live q) (a : f.Middle q.2.1) :
    s.m.Box (f.road.hood .regular q) (0.205 * f.c.ω) :=
  s.acts.core l (Chance.yWidth_eq (.inr (Price.sub_symm a)))

theorem paid_y (h : Cheap p s.h U) : Cheap p s.y U :=
  s.acts.read_paid s.acts.clean h.paid

variable [TransferTheory] [FilterTheory] [Bare.Theory]

theorem hol_c (q) : Hol s.c (f.road.hood .regular q) :=
  s.acts.X.regular s.t q

variable [SW.Theory]

/-- Bootstrap in a zone. We permit price loss d in the source g;
the primitive y needs to gain d there. -/
theorem boot (z : Zone f U) {d : ℝ} (lo : 0.270 * f.c.ω ≤ d) (hi : d ≤ 0.602 * f.c.ω)
    (b : Cheap (p - d - 0.9999 * f.c.ω) s.b U)
    (gain : ∀ w ≤ p, Cheap (w - d) s.g U → Cheap w s.y U) :
    Cheap p s.h U ∧ Cheap (p - d) s.g U := by
  have k := pos f.c
  have step (w) (h : w ≤ p) (a : Paid (area U) (w - 0.002 * f.c.ω) s.h) :
      Paid (area U) w s.h ∧ Cheap (w - d) s.g U := by
    have reg : Region s.d.gig.M (s.d.current s.Λ) s.t (area U) (0.266 * f.c.ω) :=
      s.acts.region z
    obtain ⟨c, g⟩ := s.acts.costs (p := w - d) reg s.acts.clean s.acts.b_lit
      (a.mono (by linarith only [k, lo]))
      (b.paid.mono (by change w - d - f.c.ω + _ ≤ _; linarith only [h]))
    have write := s.acts.write_paid s.acts.read (gain w h g).paid
    refine ⟨?_, g⟩
    rw [s.h_eq]
    exact fun _ q => ((c _ q).mono (by linarith only [hi])).add (write _ q)
  have init : ∃ w, Paid (area U) w s.h :=
    (s.acts.rich s.t).imp fun _ h => Paid.of_price h
  have pay : Paid (area U) p s.h :=
    Paid.boost init (by positivity) (fun w h a => (step w h a).1)
  exact step _ le_rfl (pay.mono (by linarith only [k]))

variable [IntegrationTheory] [GenericAPI.BoundTheory]

theorem rooted (z : Zone f U) (i : Interval U)
    (hX : U X) (k : Price (reach f) X)
    (b : Cheap (p - f.c.ω) s.b U) {a : EndData} (pa : Price p a)
    (root : ∀ x, U x → ∀ u, raw f s.g s.a x u = a u + walk X x s.g u) :
    Cheap p s.h U := by
  refine (s.boot z (d := reach f)
    (by unfold reach; linarith) (by unfold reach; linarith only [pos f.c])
    (b.mono (by unfold reach; linarith only [pos f.c])) ?_).1
  intro w h g q x
  by_cases l : s.y q = 0
  · rw [l]; exact .zero
  have bed := (s.acts.read.awake l).bed
  rw [s.y_eq, valve_eq, root _ x]
  exact (trim.price.smul (((pa _).mono h).add (price_walk s.lift_g
    (bed.price.sub k) (fun _ t => g _ (i hX x t))))).mono (zero_add _).ge

theorem center_gap (b : Cheap p s.b (f.c.Gap f.center)) (pa : Price p s.a) :
    Cheap p s.h (f.c.Gap f.center) :=
  s.rooted (Zone.center s.d.valid) (Interval.gap ..) .refl
    ((gap_mid .refl).bed.price)
    (b.mono (by linarith only [pos f.c])) pa
    (fun _ x _ => Bridge.gap f s.lift_g x)

theorem far (b : ∀ q : Place, Far f q.2.1 → f.road.Act q.2.1 →
    Price (p - f.c.ω) (s.b q)) : Cheap p s.h (Far f) := by
  refine s.rooted (far_zone f s.d.valid) (far_interval f)
    (far_top f) (.mon _) ?_ Price.zero (fun _ x _ => (Bridge.far f x).trans (zero_add _).symm)
  intro q x
  by_cases k : s.b q = 0
  · rw [k]; exact .zero
  exact b q x (far_act f x (s.acts.b_lit.awake k).bed)

private theorem low (z : Zone f U) (i : Interval U) (xo : U f.road.outlet)
    (h : ∀ x, U x → f.road.Quiet x)
    (b : Cheap p s.b U) : Cheap p s.h U :=
  s.rooted z i xo f.outlet_middle.bed.price (b.mono (by linarith only [pos f.c])) Price.zero
    (fun _ x _ => (Bridge.quiet f s.lift_g (h _ x)).trans (zero_add _).symm)

theorem outlet (b : Cheap p s.b (f.c.Gap f.road.outlet)) :
    Cheap p s.h (f.c.Gap f.road.outlet) :=
  s.low (Zone.outlet s.d.valid) (Interval.gap ..) .refl (fun _ x => x.inHalf) b

theorem quiet (b : Cheap p s.b f.road.Quiet) : Cheap p s.h f.road.Quiet :=
  s.low (Zone.quiet s.d.valid) (Interval.gate ..) (Chance.InHalf.refl) (fun _ x => x) b

theorem quiet_act (b : Cheap p s.b (fun x => f.road.Act x ∧ f.road.Quiet x)) :
    Cheap p s.h (fun x => f.road.Act x ∧ f.road.Quiet x) :=
  s.low ((Zone.act s.d.valid).inter (Zone.quiet s.d.valid))
    ((Interval.act _).inter (Interval.gate ..))
    ⟨act_mid _ f.outlet_middle, Chance.InHalf.refl⟩ (fun _ x => x.2) b

/-- The principal term in the center gap. -/
theorem principal (b : Cheap p s.b (f.c.Gap f.center)) (pa : Price p s.a)
    (x : f.c.Gap f.center q.2.1) :
    Price (p + 0.2 * f.c.ω) (s.h q - s.m.write (s.a ∘ side) q) := by
  by_cases l : s.live q
  case neg =>
    have k : s.a (side q) = 0 :=
      of_not_not fun u => l ⟨(gap_mid x).bed, s.base.all u _, trivial⟩
    have zero : s.h q = 0 := s.acts.clean.blank l
    have w : s.m.write (s.a ∘ side) q = s.m.write 0 q :=
      congrArg ((s.m.G q).write _) k
    rw [zero, w, s.m.lin_write.map_zero, Pi.zero_apply, sub_zero]
    exact .zero
  have z := Zone.center s.d.valid
  have k := pos f.c
  have reg : Region s.d.gig.M (s.d.current s.Λ) s.t (area (f.c.Gap f.center))
      (0.205 * f.c.ω) := {
    lo := by positivity
    hi := by linarith only [k]
    cover a e := ⟨_, Road.hood_self, fun _ y => z.hood a y, s.box e (gap_mid a), e.cover⟩ }
  obtain ⟨c, g⟩ := s.acts.costs (p := p - 0.205 * f.c.ω) reg s.acts.clean s.acts.b_lit
    ((s.center_gap b pa).paid.mono (by linarith))
    (b.paid.mono (by change _ - f.c.ω + _ ≤ _; linarith only [k]))
  rw [s.h_eq, Pi.add_apply, add_sub_assoc, ← Pi.sub_apply, ← s.m.lin_write.map_sub]
  refine ((c q x).mono (by linarith only [k])).add ((s.m_pure l).write ?_)
  change Price _ (s.y (sit q.2.1 (side q)) - s.a (side q))
  rw [s.y_eq, mid f (gap_mid x), Bridge.gap f s.lift_g x, add_sub_cancel_left]
  exact price_walk s.lift_g x (fun _ t => (g _ (Interval.gap _ _ .refl x t)).mono
    (by eprice [f.c.y.pos]))

/-! ## Short slabs -/

section

omit [GenericAPI.BoundTheory]

abbrev high (j : HalfBelt) : EndData := fun u => s.y (sit (head f j) u)

abbrev lowEnd (j) := goal s.a j

theorem route :
    s.z j u = s.lowEnd j u - s.high j u - walk (head f j) (foot f j) s.g u := by
  rw [high, s.y_eq]
  exact Bridge.route f s.lift_g

theorem stem_y (a : Stem f j x) :
    s.y (sit x u) = s.high j u + walk (head f j) x s.g u + sw f j x • s.z j u := by
  rw [high, s.y_eq]
  exact Bridge.stem f s.lift_g a

theorem high_gate : s.high .gate = s.a := funext s.center_trace

end

theorem stem_row (l : Fin 2)
    (hi : Price p (s.high j)) (lo : Price p (s.lowEnd j))
    (g : Cheap (p - 0.396 * f.c.ω) (fun q => s.g q l) (Stem f j)) (v : Slice) :
    Price p (s.z j v l) ∧ ∀ x, Stem f j x → Price p (s.y (sit x v) l) := by
  have walk {x} (a : Stem f j x) : Price p (walk (head f j) x s.g v l) :=
    price_row s.lift_g (a.distance (head_stem f)) fun _ t =>
      (g _ (stem_interval f (head_stem f) a t)).mono (by eprice [f.c.y.pos])
  have pin : Price p (s.z j v l) := by
    rw [s.route]
    exact ((lo v l).sub (hi v l)).sub (walk (foot_stem f))
  refine ⟨pin, fun x a => ?_⟩
  rw [s.stem_y a]
  exact ((hi v l).add (walk a)).add (((sw_price f).smul pin).mono (zero_add _).ge)

theorem stem
    (hi : Price p (s.high j)) (pa : Price p s.a)
    (b : Cheap (p - 1.395 * f.c.ω) s.b (Stem f j)) :
    Cheap p s.h (Stem f j) ∧ Price p (s.z j) ∧ Cheap (p - 0.396 * f.c.ω) s.g (Stem f j) := by
  have lo : Price p (s.lowEnd j) := by cases j; exact pa; exact .zero
  have k := pos f.c
  obtain ⟨h, g⟩ := s.boot (stem_zone f s.d.valid) (d := 0.396 * f.c.ω)
    (by linarith only [k]) (by linarith only [k]) (b.mono (by linarith only [k]))
    (p := p) (fun w a g q x l => (s.stem_row l (hi.mono a) (lo.mono a)
      (fun _ y => g _ y l) (side q)).2 _ x)
  exact ⟨h, fun v l => (s.stem_row l hi lo (fun _ y => g _ y l) v).1, g⟩

theorem wire
    (b : Cheap p s.b (fun x => f.road.Act x ∧ f.road.InHalf .wire x))
    (pa : Price p s.a) :
    Cheap p s.h (f.road.InHalf .wire) ∧ Price p (s.z .wire) := by
  have k := pos f.c
  have a : Cheap p s.h (Far f) := s.far fun q x y =>
    (b q ⟨y, far_half f x⟩).mono (by linarith only [k])
  have hi : Price p (s.high .wire) := fun _ => s.paid_y a _ (far_head f)
  obtain ⟨m, t, _⟩ := s.stem hi pa (fun _ x => (b _ ⟨x.act, x.half⟩).mono (by linarith only [k]))
  exact ⟨fun q x => (cover_wire f x).elim (a q) (m q), t⟩

theorem half_act
    (b : Cheap p s.b (fun x => f.road.Act x ∧ f.road.InHalf j x))
    (pa : Price p s.a) :
    Cheap p s.h (fun x => f.road.Act x ∧ f.road.InHalf j x) ∧ Price p (s.z j) := by
  cases j
  · obtain ⟨h, z⟩ := s.wire b pa
    exact ⟨fun q x => h q x.2, z⟩
  · have hi : Price p (s.high .gate) := s.high_gate ▸ pa
    obtain ⟨m, t, _⟩ := s.stem hi pa (fun _ x => (b _ ⟨x.act, x.half⟩).mono
      (by linarith only [pos f.c]))
    have k := s.quiet_act (fun q x => b q ⟨x.1, quiet_gate f x.2⟩)
    exact ⟨fun q x => (cover_gate f x.2).elim (m q) (fun y => k q ⟨x.1, y⟩), t⟩

theorem half (b : Cheap p s.b (f.road.InHalf j)) (pa : Price p s.a) :
    Cheap p s.h (f.road.InHalf j) ∧ Price p (s.z j) := by
  cases j
  · exact s.wire (fun q x => b q x.2) pa
  · obtain ⟨m, t⟩ := s.half_act (fun q x => b q x.2) pa
    have k := s.quiet (fun q x => b q (quiet_gate f x))
    exact ⟨fun q x => (cover_gate f x).elim (fun a => m q ⟨a.act, x⟩) (k q), t⟩

theorem act (b : Cheap p s.b f.road.Act) (pa : Price p s.a) :
    Cheap p s.h f.road.Act ∧ ∀ i, Earn p (s.z i) := by
  have k (i) := s.half_act (j := i) (fun q x => b q x.1) pa
  refine ⟨fun q x => ?_, fun i => (k i).2⟩
  exact Chance.InHalf.total.elim (fun y => (k _).1 q ⟨x, y⟩) (fun y => (k _).1 q ⟨x, y⟩)

theorem price (b : Earn p s.b) (pa : Price p s.a) :
    Earn p s.h ∧ ∀ i, Earn p (s.z i) :=
  ⟨s.acts.price b pa, (s.act (fun q _ => b q) pa).2⟩

end Scene

/-! ## Sparse forcing and the short-slab asymptotic -/

namespace Scene

structure Sparse (s : Scene f T) (p : ℝ) (j : HalfBelt) : Prop
    extends Thin f.road s.label p s.b j where
  zero : s.a = 0

variable {s : Scene f T} [ArcTheory]

theorem liftJ : Lifts s.J := Gig.lift (s.acts.ears s.acts.b_lit) _

variable [TransferTheory] [FilterTheory] [Bare.Theory]

theorem error_blank (k : ¬ s.live q) : (s.g + s.J) q = 0 :=
  (s.acts.source.add (s.acts.ears s.acts.b_lit)).blank k

namespace Sparse

variable (w : s.Sparse p j)
include w
section
omit [TransferTheory] [FilterTheory] [Bare.Theory]

theorem weakJ (a : Stem f j q.2.1) :
    Price (p + 0.19 * f.c.ω) (s.J q 0) := by
  by_cases l : s.live q
  · change Price _ (EE.half / s.m.gain q * _)
    rw [div_eq_mul_inv]
    exact ((Pit.price_half.mul (s.m_pure l).inverse_gain).mul (w.weak q a.act a.half)).mono
      (by change _ ≤ 0 + (f.c.ω - _) + _; linarith only [pos f.c])
  · have z : s.J q = 0 := (s.acts.ears s.acts.b_lit).blank l
    rw [z]; exact .zero

omit [ArcTheory]

theorem pa : Price r s.a := by rw [w.zero]; exact .zero

theorem low : Price r (s.lowEnd j) := by cases j; exact w.pa; exact .zero

theorem b : Cheap (p - f.c.ω) s.b (Stem f j) := fun _ a => w.price _ a.act a.half

end

variable [SW.Theory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem hi : Price (p + f.c.ω) (s.high j) := by
  cases j
  · have k := s.far (p := p + f.c.ω) (fun q x y =>
      (w.far rfl q y (far_high f x)).mono (by linarith))
    exact fun _ => s.paid_y k _ (far_head f)
  · rw [s.high_gate]; exact w.pa

theorem step :
    Cheap (p + 0.395 * f.c.ω) s.h (Stem f j) ∧
    Price (p + 0.395 * f.c.ω) (s.z j) ∧
    Cheap (p - 0.001 * f.c.ω) s.g (Stem f j) := by
  rw [show p - 0.001 * f.c.ω = p + 0.395 * f.c.ω - 0.396 * f.c.ω by ring]
  exact s.stem (w.hi.mono (by linarith only [pos f.c])) w.pa (w.b.mono (by linarith))

theorem error : Cheap (p + 0.19 * f.c.ω) (s.g + s.J) (Stem f j) := by
  intro t a
  by_cases l : s.live t
  · have z := stem_zone (s := j) f s.d.valid
    exact (s.box l a.middle).source_error (s.acts.clean.regular s.t t) (s.hol_c t)
      ((w.step.1.hood z a).mono (by linarith))
      ((w.b.hood z a).mono (by change _ - 2 * f.c.ω + _ ≤ _; linarith only [pos f.c]))
      t Road.hood_self
  · rw [s.error_blank l]; exact .zero

theorem weak_y : Cheap (p + 0.56 * f.c.ω) (fun t => s.y t 0) (Stem f j) := by
  have k : Cheap (p + 0.19 * f.c.ω) (fun t => s.g t 0) (Stem f j) := by
    intro t a
    simpa using ((w.error t a) 0).sub (w.weakJ a)
  intro t a
  exact (s.stem_row 0 (w.hi.mono (by linarith only [pos f.c])) w.low
    (k.mono (by linarith only [pos f.c])) (side t)).2 _ a

variable [ElemTheory]

theorem radial : Cheap (p - 0.015 * f.c.ω) (f.c.dp 2 s.y) (Stem f j) := by
  intro t a
  rw [s.dp a.middle.front, add_assoc, burst_sum s.d.valid a.half]
  obtain ⟨_, z, g⟩ := w.step
  exact ((g t a).mono (by linarith only [pos f.c])).add
    (((rho_price f).smul (z _)).mono (by eprice [f.c.y.pos]))

theorem better : Cheap (p + 0.34 * f.c.ω) (fun t => (s.g + s.J) t 0) (Stem f j) := by
  intro t a
  by_cases l : s.live t
  · have z := stem_zone (s := j) f s.d.valid
    exact (s.box l a.middle).upgrade (s.acts.clean.regular s.t t) (s.hol_c t)
      (Eq.refl false) le_rfl s.h_eq (w.step.1.hood z a) (w.b.hood z a)
      (w.radial.hood z a) 0 (w.weak_y.hood z a) t Road.hood_self
  · beta_reduce; rw [s.error_blank l]; exact .zero

theorem short (v) :
    Price (p + 0.51 * f.c.ω) (s.z j v - leading f.road s.label j s.b v) ∧
    Price (p + 0.71 * f.c.ω) (s.z j v 0 - leading f.road s.label j s.b v 0) := by
  have e : s.z j v - leading f.road s.label j s.b v =
      (s.lowEnd j v - s.high j v) - walk (head f j) (foot f j) (s.g + s.J) v := by
    rw [lin_walk.map_add, Pi.add_apply, s.route, sub_add_eq_sub_sub]
    rfl
  have base := (w.low v).sub (w.hi v)
  have lift := s.lift_g.add s.liftJ
  have d := (foot_stem (s := j) f).distance (head_stem f)
  have mid := fun x t => stem_interval f (head_stem (s := j) f) (foot_stem f) (z := x) t
  constructor
  · rw [e]
    exact (base.mono (by linarith only [pos f.c])).sub (price_walk lift d
      (fun _ t => (w.error _ (mid _ t)).mono (by eprice [f.c.y.pos])))
  · rw [← Pi.sub_apply, e]
    exact ((base 0).mono (by linarith only [pos f.c])).sub (price_row lift d
      (fun _ t => (w.better _ (mid _ t)).mono (by eprice [f.c.y.pos])))

end Sparse
end Scene
/-! ## Assembly -/

theorem Scene.side_eq (s : Scene f T) : s.label.side = false := by
  have h : s.label.D = 0 := (s.note _).d
  simp [Register.Label.side, h]

variable [ArcTheory] [TransferTheory] [FilterTheory] [Bare.Theory] [SW.Theory]
  [IntegrationTheory] [GenericAPI.BoundTheory] [ElemTheory]

theorem Scene.light (s : Scene f T) :
    Light f.road s.label s.d.n s.b s.a s.h s.z s.Λ where
  lane := s.acts.clean.lane (fun _ => trivial)
  ends j := (s.trace_z j).ends (s.note _)
  lifts := Gig.lift s.acts.clean s.t
  lifts_z j := by
    have v := (s.lifts j).comp ((LiftsOn.const s.t).pair .id) (U := univ) (mapsTo_univ ..)
    exact v
  slice q := by rw [s.side_eq]; exact s.acts.slice _ _
  test q a := by rw [s.side_eq]; exact s.test a
  trace _ v y := s.center_trace (v, y)
  launch k e := ((s.note _).not_pureD ⟨_, _, k, e⟩).elim
  still k := (k (s.note _).d).elim
  glow k := (k (s.note _).d).elim
  price := s.price
  act := s.act
  half _ b a := s.half b (a (s.note _))
  half_act _ b a := s.half_act b (a (s.note _))
  quiet _ := s.quiet
  gap _ b a := s.center_gap b (a (s.note _))
  quiet_act _ := s.quiet_act
  outlet _ := s.outlet
  principal _ b a _ x := s.principal b a x
  short _ a b := Sparse.short (s := s) ⟨b, a⟩

theorem Session.plays (s : Session f T) :
    s.d.Plays s.Λ s.H (fun t => (s.scene t).z) :=
  ⟨Gig.lifts s.acts.clean, s.lifts, fun t => (s.scene t).light⟩

variable [Geo.MeridianTheory]
open scoped ComplexConjugate

theorem scarlet_fits {Λp} (v : Kit f Λp) (k : conj Λp = Λp) :
    (scarlet f Λp).Fits Λp (·.PureE) := by
  refine ⟨scarlet_real k, ?_⟩
  intro U _ _ _ d e
  let s : Session f U := ⟨d, Λp, e, _, play_red v d e⟩
  exact s.plays

/-- Lane inversion at the hard labels. -/
theorem ready [GenericAPI.FubiniTheory] : Theory where
  slate {f} u _ p b := all_ready b ⟨u, p⟩ _ (scarlet_fits ⟨u, p⟩ b)
  mix u _ p := ⟨_, Kit.mixer ⟨u, p⟩⟩
  sharp u _ p := (Kit.ruler ⟨u, p⟩).sharp
  rings u := Bridge.rings ⟨u, .zero⟩
  ears {f} u _ ℓ b a e i := by
    obtain ⟨p, k⟩ := i.rich
    let d : Team f K := ⟨⟨_, fun _ => ℓ, i.cap, u.valid, u.won⟩, fun _ => b, fun _ => a,
      p, fun _ => i, fun _ => k, .const _,
      i.lifts_b.comp (.snd .id) (Set.mapsTo_univ ..),
      i.lifts_a.comp (.snd .id) (Set.mapsTo_univ ..)⟩
    have h := Kit.red_engine ⟨u, .zero⟩ d.gig d.labels (fun _ => e)
    exact Gig.lift (h.ears d.lit) 0

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.ED.ready

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED
