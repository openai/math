module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorDFWaveEDVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# The pure D solve

Follows the beam trajectory instead of treating angular transport
as error. Also gives the associated a priori estimate, used even
if the D solution arose by other means.

One primitive used in the inversion engine is a scalar transport
inverse by characteristics on short tubes of D rays. We implement
the linear operator, its analytic properties along rays and through
hoods, and also an a priori estimate formulated with the same flights.

We need both the (small) clock and the angular rate, which may be
large. We allow a taper and tube badge. This lets us make the
operator independent of envelope orders and makes lifting through a
varying inventory easier.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED

set_option autoImplicit false

@[expose] public section

noncomputable section

section

open ZoomCalc Spool T.Glide
open Set

variable [Zoom]

/-! ## Some calculus helpers -/

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A]

/-- Use even when we only know two paths agree up to a given time. -/
private theorem same_velocity [PriceGroup A] {f g : K → A} {x : K} {u v}
    (hx : x ≠ 0) (hf : HasDifZ f x 1 u) (hg : HasDifZ g x 1 v)
    (eq : ∀ t ∈ Icc (0 : K) 1, f (t * x) = g (t * x)) :
    u = v := by
  apply sub_eq_zero.mp
  apply zero_of_price
  intro p
  obtain ⟨r, hr⟩ := (hf.sub hg) p
  obtain ⟨w, hw⟩ := exists_price x
  let t := min 1 (mon (r - w))
  have tp : 0 < t := lt_min zero_lt_one (mon_pos _)
  have ts : Price (r - w) t := (Price.mon _).of_abs_le (by
    rw [abs_of_pos tp, abs_of_pos (mon_pos _)]
    exact min_le_right ..)
  have h := hr (-(t * x)) (((ts.mul hw).mono (sub_add_cancel ..).ge).neg)
    (neg_ne_zero.mpr (mul_ne_zero tp.ne' hx))
  have m : 1 - t ∈ Icc (0 : K) 1 :=
    ⟨sub_nonneg.mpr (min_le_left ..), sub_le_self _ tp.le⟩
  have e : f x = g x := by simpa using eq 1 ⟨zero_le_one, le_rfl⟩
  dsimp only at h
  rw [smul_eq_mul, mul_one, ← sub_eq_add_neg, ← one_sub_mul, eq _ m, e] at h
  apply Price.sub_symm
  simpa using h

variable [Arcs A] [Cart A] [IntegrationTheory]
variable {B : Type} [Reps A B] [AddCommGroup B] [Module ℝ B] [RepsCart A B]

private theorem mvt {a b : K} (l : a < b) {p q} {f : K → A}
    (len : Price p (b - a)) (h : LiftsOn f (uIcc a b))
    (der : ∀ x ∈ uIoo a b, ∃ v, HasDifZ f x 1 v ∧ Price q v) :
    Price (q + p) (f b - f a) := by
  rw [uIcc_of_le l.le] at h
  rw [uIoo_of_le l.le] at der
  refine Cart.price_iff.mpr (fun i => ?_)
  let L := (LinearMap.proj i).comp Cart.coord.toLinearMap
  have vx x (hx : x ∈ Ioo a b) : HasDifZ f x 1 (difZ f x 1) ∧ Price q (difZ f x 1) := by
    obtain ⟨v, d, y⟩ := der x hx
    rw [d.difZ]
    exact ⟨d, y⟩
  obtain ⟨x, hx, eq⟩ := mean_valueZ l (h.linear L) (fun t ht => (vx t ht).1.linear L)
  change Price _ (L (f b - f a))
  rw [map_sub, eq]
  exact (Cart.price_iff.mp (vx x hx).2 i).mul len

theorem price_mvt {a b : K} {p q} {f : K → A}
    (len : Price p (b - a)) (h : LiftsOn f (uIcc a b))
    (der : ∀ x ∈ uIoo a b, ∃ v, HasDifZ f x 1 v ∧ Price q v) :
    Price (q + p) (f b - f a) := by
  rcases lt_trichotomy a b with l | rfl | l
  · exact mvt l len h der
  · rw [sub_self]; exact .zero
  · rw [uIcc_comm] at h
    rw [uIoo_comm] at der
    exact (mvt l len.sub_symm h der).sub_symm

theorem box_unit (x : K) {f : K → A} (h : LiftsOn f (uIcc 0 x)) :
    (∫ᶻ t in 0..x, f t) = x • ∫ᶻ t : K, f (t * x) ∂unitZ := by
  rw [boxZ_eq_unitZ (by rwa [boxZ_set_k]), Cart.content_k, sub_zero]
  congr 2
  funext t
  congr 1
  change 0 + (x - 0) * t = _
  simp [mul_comm]

end

/-! ## Trajectories -/

namespace Flight
open scoped KArith

variable [Request] [Design] [Forecast] {f : Gateway}

structure Pass (l : f.Leaf) (n : ℕ) (q : Place) : Prop where
  won : f.Won
  cap : n ≤ f.c.wall
  tube : (f.arrow l).tube n q.2
  bed : f.c.Bed q.2.1

abbrev age (l : f.Leaf) (q : Place) := (f.arrow l).clock q.2

abbrev span (l : f.Leaf) (q : Place) := (f.arrow l).interval f.c q.2

abbrev rate (l : f.Leaf) (q : Place) := (f.arrow l).rate q.2

def visit (l : f.Leaf) (q : Place) (v : K) : Place := (q.1, (f.arrow l).path q.2 v)

/-- Position at fraction t (usually in [0,1]). -/
def step (l : f.Leaf) (q : Place) (t : K) : Place := visit l q (t * age l q)

def deltaXY (l : f.Leaf) (q : Place) : Place :=
  (0, tailXY ((f.arrow l).v f.c (mid q)))

variable {l : f.Leaf} {n : ℕ} {q : Place}

theorem in_span {t : K} (h : t ∈ Icc (0 : K) 1) : t * age l q ∈ span l q :=
  ⟨t, h, by rw [sub_self]; exact .zero⟩

theorem zero_mem : 0 ∈ span l q := by
  simpa using (in_span (l := l) (q := q) (t := 0) ⟨le_rfl, zero_le_one⟩)

theorem last_mem : age l q ∈ span l q := by
  simpa using (in_span (l := l) (q := q) (t := 1) ⟨zero_le_one, le_rfl⟩)

theorem near : span l q ∈ nhdsZ (age l q) :=
  Filter.mem_of_superset (disc_mem_nhdsZ f.c.ω) (fun _ h =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [one_mul]; exact High.price h⟩)

theorem through_span : uIcc 0 (age l q) ⊆ span l q := by
  suffices (· * age l q) '' uIcc 0 1 ⊆ span l q by
    simpa only [image_mul_const_uIcc, zero_mul, one_mul]
  rw [uIcc_of_le zero_le_one]
  rintro _ ⟨_, h, rfl⟩
  exact in_span h

namespace Pass
variable (d : Pass l n q)
include d

theorem here : (f.arrow l).ReadyAt f.road n (f.start l) q.2 :=
  (d.won.rays l).here d.cap d.tube

theorem along {v} (hv : v ∈ span l q) : Pass l n (visit l q v) :=
  ⟨d.won, d.cap, (d.here.path hv).tube, (d.here.path hv).bed d.bed⟩

theorem steps {t} (ht : t ∈ Icc (0 : K) 1) : Pass l n (step l q t) := d.along (in_span ht)

theorem endpt : visit l q (age l q) = q := Prod.ext rfl d.here.endpt

theorem clock {v} (hv : v ∈ span l q) : age l (visit l q v) = v :=
  (d.here.path hv).clock

theorem flow {v} (hv : v ∈ span l q) {t} (ht : t ∈ Icc (0 : K) 1) :
    step l (visit l q v) t = visit l q (t * v) :=
  Prod.ext rfl ((d.here.path hv).flow ht)

variable [ArcTheory]

theorem arrive : HasDifZ (visit l q) (age l q) 1 (rate l q • deltaXY l q) := by
  have h : HolAt ((f.arrow l).path q.2) (age l q) :=
    ⟨_, (d.here.path last_mem).hol⟩
  have v := (h.hasDifZ 1).congr_value (d.here.velocity (mid q) rfl)
  rw [deltaXY, Prod.smul_mk, smul_zero]
  exact (.pair (.const _) v)

theorem velocity {v} (hv : v ∈ span l q) (v0 : v ≠ 0) :
    HasDifZ (visit l q) v 1 (rate l (visit l q v) • deltaXY l (visit l q v)) := by
  have h : HolAt (visit l q) v :=
    ⟨_, .pair (.const _) (d.here.path hv).hol⟩
  have b := (d.along hv).arrive
  rw [d.clock hv] at b
  refine (h.hasDifZ 1).congr_value (same_velocity v0 (h.hasDifZ 1) b ?_)
  intro t ht
  simpa only [step, d.clock hv] using (d.flow hv ht).symm

end Pass

/-- Compatibility with transport vector. -/
def Pilot (m : Motor f.c) (l : f.Leaf) (q : Place) : Prop :=
  m.side = true ∧ ∀ i, m.speed q i = ((f.arrow l).v f.c (mid q) i : KC)

variable {m : Motor f.c}

theorem Pilot.wind [ArcTheory] (a : Pilot m l q) {y : Tape} (hy : HolAt y q) :
    m.wind y q = difZ y q (deltaXY l q) := by
  let v := (f.arrow l).v f.c (mid q)
  have h : deltaXY l q = v 2 • f.c.velocity 2 + v 3 • f.c.velocity 3 := by
    simp [Chance.velocity_eq, deltaXY, tailXY, v]
  rw [Motor.wind, ite_eq_left a.1, a.2, a.2, h, hy.difZ_dir_add, hy.difZ_dir_smul, hy.difZ_dir_smul,
    diff_eq hy, diff_eq hy]
  exact congrArg₂ (· + ·) (algebraMap_smul ..) (algebraMap_smul ..)

section
variable {A R : Type} [Reps A R] {U : Set A} (w : f.Won)
variable {i : A → f.Leaf} {x : A → Place} {t : A → K}
include w

theorem lift_age (hi : LiftsOn i U) (hx : LiftsOn x U) :
    LiftsOn (fun z => age (i z) (x z)) U :=
  w.travel.clock.comp (hi.pair hx.snd) (mapsTo_univ ..)

theorem lift_rate (hi : LiftsOn i U) (hx : LiftsOn x U) :
    LiftsOn (fun z => rate (i z) (x z)) U :=
  w.travel.rate.comp (hi.pair hx.snd) (mapsTo_univ ..)

theorem lift_visit (hi : LiftsOn i U) (hx : LiftsOn x U) (ht : LiftsOn t U) :
    LiftsOn (fun z => visit (i z) (x z) (t z)) U :=
  hx.fst.pair (w.travel.path.comp (hi.pair (hx.snd.pair ht)) (mapsTo_univ ..))

theorem lift_step (hi : LiftsOn i U) (hx : LiftsOn x U) (ht : LiftsOn t U) :
    LiftsOn (fun z => step (i z) (x z) (t z)) U :=
  lift_visit w hi hx (ht.mul (lift_age w hi hx))

end

section
variable [IntegrationTheory]

/-- A priori bound along a trajectory from a bound on the directional
derivative. -/
theorem Pass.sharp [ArcTheory] (d : Pass l n q) {p} {y}
    (pilot : ∀ v ∈ span l q, Pilot m l (visit l q v))
    (hol : ∀ v ∈ span l q, HolAt y (visit l q v))
    (lifts : LiftsOn (fun v => y (visit l q v)) (span l q))
    (bound : ∀ v ∈ span l q, Price p (m.wind y (visit l q v))) :
    Price (p + 0.069 * f.c.ω) (y q - y (visit l q 0)) := by
  conv => arg 2; lhs; rw [← d.endpt]
  refine (price_mvt (p := 0.269 * f.c.ω) (q := -0.2 * f.c.ω + p) ?_
    (lifts.mono through_span) ?_).mono (by karith)
  · simpa using d.here.price_clock
  · intro v hv
    have h := through_span (show v ∈ uIcc _ _ from Ioo_subset_Icc_self hv)
    have z : v ≠ 0 := by
      intro e
      rcases le_total 0 (age l q) with a | a
      · rw [uIoo_of_le a, e] at hv; exact lt_irrefl _ hv.1
      · rw [uIoo_of_ge a, e] at hv; exact lt_irrefl _ hv.2
    refine ⟨_, (d.velocity h z).comp (hol _ h), ?_⟩
    rw [(hol _ h).difZ_dir_smul, ← (pilot _ h).wind (hol _ h)]
    exact (d.along h).here.price_rate.smul (bound _ h)

end

/-! ## The operator -/

def foot (l : f.Leaf) (q : Place) : Slice :=
  (q.1, (visit l q 0).2.1)

def load (l : f.Leaf) (g : Tape) (q : Place) : Amp := rate l q • g q

def sample (l : f.Leaf) (g : Tape) (q : Place) (t : K) : Amp :=
  load l g (step l q t)

def drift (l : f.Leaf) (g : Tape) (q : Place) : Amp :=
  age l q • ∫ᶻ t, sample l g q t ∂unitZ

def raw (l : f.Leaf) (g : Tape) (a : EndData) (q : Place) : Amp :=
  a (foot l q) + drift l g q

def fee (χ : K → K) (l : f.Leaf) (q : Place) : K :=
  χ q.2.1 * (f.arrow l).badge q.2

theorem lin_drift (l : f.Leaf) : Lin (drift l) := by
  constructor
  · intro g h
    funext q
    simp [drift, sample, load, smul_add, integralZ_add]
  · intro x g
    funext q
    simp only [drift, sample, load, Pi.smul_apply]
    rw [smul_comm x, Total.smul_integral _ x]
    simp_rw [smul_comm x]

def valve (χ : K → K) (l : f.Leaf) : Valve where
  toFun d q := fee χ l q • raw l d.1 d.2 q
  map_add' d d' := by
    funext q
    simp [raw, (lin_drift l).map_add, smul_add]
    abel
  map_smul' x d := by
    funext q
    simp [raw, (lin_drift l).map_smul, smul_add, smul_comm x]

variable {g : Tape} {a : EndData} {χ : K → K}

theorem valve_eq : valve χ l (g, a) q = fee χ l q • raw l g a q := rfl

theorem bar (χ : K → K) (l : f.Leaf) (g a) :
    star (valve χ l (g, a)) = valve χ l (star g, star a) := by
  funext q
  change Pit.barV _ = _
  simp only [valve_eq, raw, drift, map_smul, map_add, map_integralZ, sample, load]
  rfl

/-- A scalar outer tape cut. No tube condition needed for its regularity. -/
structure Cover (f : Gateway) (χ : K → K) : Prop where
  price (x) : Price 0 (χ x)
  lifts : Lifts χ
  hol (w x) : f.c.Bed x →
    Hol χ (disc (f.c.normalWidth f.center w x) x)
  bed (x) : χ x ≠ 0 → f.c.Bed x
  one {l : f.Leaf} {n q} : Pass l n q → f.c.FrontRow q.2.1 → χ q.2.1 = 1

theorem Pass.fee (d : Pass l n q) : fee χ l q = χ q.2.1 := by
  rw [Flight.fee, d.here.badge, mul_one]

theorem Pass.pay (d : Pass l n q) :
    valve χ l (g, a) q = χ q.2.1 • raw l g a q := by
  rw [valve_eq, d.fee]

theorem source (h : valve χ l (g, a) q ≠ 0) :
    χ q.2.1 ≠ 0 ∧ (f.arrow l).badge q.2 ≠ 0 ∧
    (a (foot l q) ≠ 0 ∨ ∃ t ∈ Icc (0 : K) 1, g (step l q t) ≠ 0) := by
  rw [valve_eq, fee, raw, drift] at h
  obtain ⟨u, v⟩ := mul_ne_zero_iff.mp (left_ne_zero_of_smul h)
  refine ⟨u, v, ?_⟩
  by_contra! hf
  have nz : EqOn (sample l g q) (fun _ => 0) unitZ.set := by
    rw [unitZ_set_k]
    intro t ht
    simp [sample, load, hf.2 t ht]
  rw [integralZ_congr nz, integralZ_zero, smul_zero, add_zero, hf.1, smul_zero] at h
  exact h rfl

/-- A nonzero result inherits the tube constraint. This is important
for liftability: no discontinuous tube membership test. -/
theorem Cover.passes (c : Cover f χ) (w : f.Won) (b : n ≤ f.c.wall)
    (hg : ∀ q, g q ≠ 0 → (f.arrow l).tube n q.2)
    (ha : ∀ s, a s ≠ 0 → (f.arrow l).tube n (s.2, f.start l))
    (h : valve χ l (g, a) q ≠ 0) : Pass l n q := by
  obtain ⟨u, v, z⟩ := source h
  have bed := c.bed _ u
  have m := (w.rays l).marginal b bed v
  refine ⟨w, b, ?_, bed⟩
  rcases z with z | ⟨t, ht, z⟩
  · exact m.launch (ha _ z)
  · exact m.path ht (hg _ z)

/-- Matching across decks or changes of parameter pair. -/
theorem Pass.match_eq (d : Pass l n q) {u : Pair} {v : K} (hv : f.c.DeckY v)
    (ha : ∀ s, a (s + (u, 0)) = a s)
    (hg : ∀ t ∈ Icc (0 : K) 1, g (step l q t + (u, 0, v)) = g (step l q t)) :
    valve χ l (g, a) (q + (u, 0, v)) = valve χ l (g, a) q := by
  let q' := q + (u, 0, v)
  have x : q'.2.1 = q.2.1 := add_zero _
  have d' : Pass l n q' :=
    ⟨d.won, d.cap, d.here.tube_deck hv, by rw [x]; exact d.bed⟩
  have e (t) (ht : t ∈ Icc (0 : K) 1) : step l q' t = step l q t + (u, 0, v) :=
    Prod.ext rfl (d.here.move_deck hv ht)
  have ef : foot l q' = foot l q + (u, 0) := by
    have z := e 0 ⟨le_rfl, zero_le_one⟩
    simp only [step, zero_mul] at z
    exact Prod.ext rfl (congrArg (fun p => p.2.1) z)
  have sa : EqOn (sample l g q') (sample l g q) unitZ.set := by
    rw [unitZ_set_k]
    intro t ht
    rw [sample, sample, e t ht, load, load, hg t ht]
    exact congrArg (· • _) ((d.steps ht).here.rate_deck hv)
  have ag : age l q' = age l q := d.here.clock_deck hv
  rw [d'.pay, d.pay, x, raw, raw, ef, ha, drift, drift, ag, integralZ_congr sa]

/-- At a launch deck the constructed primitive takes the given
trace, provided the taper is clear (as it will be from the positive
launch depth). -/
theorem Pass.launch (d : Pass l n q) (deck : f.c.DeckY (q.2.2 - f.start l))
    (clear : χ q.2.1 = 1) :
    valve χ l (g, a) q = a (q.1, q.2.1) := by
  have z : age l q = 0 := d.here.start deck
  rw [d.pay, clear, one_smul, raw, drift, z, zero_smul, add_zero, foot, ← z, d.endpt]

/-! ## Lifts -/

theorem lift_load (w : f.Won) (h : Lifts g) : Lifts (load l g) :=
  (lift_rate w (.const l) .id).smul h

theorem lift_sample (w : f.Won) (h : Lifts g) : Lifts (sample l g q) :=
  (lift_load w h).comp (lift_step w (.const l) (.const q) .id) (mapsTo_univ ..)

variable [IntegrationTheory]

theorem lifts_family [GenericAPI.FubiniTheory] {T P : Type} [Reps T P]
    (w : f.Won) (c : Cover f χ) {i : T → f.Leaf} {G : T → Tape} {A : T → EndData}
    (li : Lifts i) (hg : Lifts (Function.uncurry G)) (ha : Lifts (Function.uncurry A)) :
    Lifts (fun z : T × Place => valve χ (i z.1) (G z.1, A z.1) z.2) := by
  simp only [valve_eq, fee, raw, drift]
  have x := (LiftsOn.id (U := (univ : Set (T × Place)))).snd
  have il := li.comp (U := (univ : Set (T × Place))) LiftsOn.id.fst (mapsTo_univ ..)
  refine ((c.lifts.comp x.snd.fst (mapsTo_univ ..)).mul
    (w.travel.badge.comp (il.pair x.snd) (mapsTo_univ ..))).smul ?_
  have ft := x.fst.pair (lift_visit w il x (.const 0)).snd.fst
  refine (ha.comp (LiftsOn.id.fst.pair ft) (mapsTo_univ ..)).add
    ((lift_age w il x).smul (.integralZ_finite ?_))
  have i₂ := il.comp (U := univ ×ˢ (unitZ (A := K)).set) LiftsOn.id.fst (mapsTo_univ ..)
  have q₂ := lift_step w i₂ LiftsOn.id.fst.snd LiftsOn.id.snd
  exact (lift_rate w i₂ q₂).smul (hg.comp (LiftsOn.id.fst.fst.pair q₂) (mapsTo_univ ..))

/-! ## Primitive estimates and transport equation -/

theorem Pass.price [GenericAPI.BoundTheory] (d : Pass l n q)
    (c : Cover f χ) (hg : Lifts g) {p : ℝ}
    (cheap : ∀ t ∈ Icc (0 : K) 1, Price (p - 0.069 * f.c.ω) (g (step l q t)))
    (launch : Price p (a (foot l q))) :
    Price p (valve χ l (g, a) q) := by
  rw [d.pay]
  refine ((c.price _).smul (launch.add ?_)).mono (zero_add _).ge
  have ps : ∀ t ∈ (unitZ (A := K)).set, Price _ (sample l g q t) := fun t ht =>
    have h := unitZ_set_k ▸ ht
    (d.steps h).here.price_rate.smul (cheap t h)
  have mass : Price 0 (unitZ (A := K)).mass := by rw [unitZ_mass]; exact .one
  have pg := price_integralZ_finite mass
    ((lift_sample d.won hg).mono (subset_univ _)) ps
  exact (d.here.price_clock.smul pg).mono (by karith)

theorem Pass.integral (d : Pass l n q) (c : Cover f χ)
    (front : f.c.FrontRow q.2.1) (hg : Lifts g) {v} (hv : v ∈ span l q) :
    valve χ l (g, a) (visit l q v) =
      a (foot l q) + ∫ᶻ t in 0..v, load l g (visit l q t) := by
  have u := d.along hv
  rw [u.pay, c.one u ((d.here.path hv).front front), one_smul, raw, drift, d.clock hv]
  have ft : foot l (visit l q v) = foot l q := by
    have z := d.flow hv (show (0 : K) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    simp only [step, zero_mul] at z
    exact Prod.ext rfl (congrArg (fun p => p.2.1) z)
  rw [ft, box_unit v ((lift_load d.won hg).comp
    (lift_visit d.won (.const l) (.const q) .id) (mapsTo_univ ..))]
  have e : EqOn (sample l g (visit l q v)) (fun t => load l g (visit l q (t * v))) unitZ.set := by
    rw [unitZ_set_k]; intro t ht; rw [sample, d.flow hv ht]
  rw [integralZ_congr e]

theorem Pass.transport [ArcTheory] (d : Pass l n q) (pilot : Pilot m l q)
    (c : Cover f χ) (front : f.c.FrontRow q.2.1) (hg : Lifts g)
    (hol : HolAt (valve χ l (g, a)) q) :
    m.wind (valve χ l (g, a)) q = g q := by
  have lift : Lifts (fun t => load l g (visit l q t)) :=
    (lift_load d.won hg).comp (lift_visit d.won (.const l) (.const q) .id) (mapsTo_univ ..)
  have e : HasDifZ (fun t => valve χ l (g, a) (visit l q t)) (age l q) 1
      (rate l q • g q) := by
    have u := (HasDifZ.const (a (foot l q))).add
      (hasDifZ_primitive (a := 0) (b := age l q) lift (subset_univ _) .univ)
    simp only [zero_add, d.endpt] at u
    refine u.congr ?_
    filter_upwards [near (l := l) (q := q)] with t ht using (d.integral c front hg ht).symm
  have h := d.arrive.comp (show HolAt (valve χ l (g, a)) _ from by rwa [d.endpt])
  rw [d.endpt, hol.difZ_dir_smul, ← pilot.wind hol] at h
  exact smul_right_injective _ d.here.rate_ne (h.difZ.symm.trans e.difZ)

namespace Pass
variable (d : Pass l n q)
include d

section
omit [IntegrationTheory]

theorem hol_step (w) {t} (ht : t ∈ Icc (0 : K) 1) :
    Hol (fun z => step l z t) (f.road.hood w q) :=
  Hol.id.fst.pair (((d.here.stable w).hol ht).comp Hol.id.snd (fun _ h => h.2))

theorem maps_step (w) {t} (ht : t ∈ Icc (0 : K) 1) :
    MapsTo (fun z => step l z t) (f.road.hood w q) (f.road.hood w (step l q t)) :=
  fun _ h => ⟨h.1, (d.here.stable w).maps ht h.2⟩

theorem hol_trace (w) (h : f.road.LaunchAt n l a) :
    Hol (fun z => a (foot l z)) (f.road.hood w q) := by
  have z : (0 : K) ∈ Icc (0 : K) 1 := ⟨le_rfl, zero_le_one⟩
  have eq : (fun x => step l x 0) = (fun x => visit l x 0) := by simp [step]
  have hs := d.hol_step w z
  rw [eq] at hs
  refine (h.hol q.1 (foot l q).2).comp (Hol.id.fst.pair hs.snd.fst) ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  have u := (d.maps_step w z hx).2.1
  dsimp only [step] at u
  rw [zero_mul, zero_mul] at u
  unfold Chance.normalWidth at u
  have off : ¬ f.c.Transverse f.center (visit l q 0).2.1 := d.here.turn
  rw [ite_eq_right off] at u
  exact u

end

theorem hol (c : Cover f χ) (h : f.road.LaunchAt n l a) (hg : Lifts g)
    {w} (along : ∀ t ∈ Icc (0 : K) 1, Hol g (f.road.hood w (step l q t))) :
    Hol (valve χ l (g, a)) (f.road.hood w q) := by
  let S := f.road.hood w q
  have sample_h (t) (ht : t ∈ Icc (0 : K) 1) : Hol (fun z => sample l g z t) S :=
    ((((d.steps ht).here.stable w).rate.comp Hol.id.snd (fun _ h => h.2)).smul
      (along t ht)).comp (d.hol_step w ht) (d.maps_step w ht)
  have avg : Hol (fun z => ∫ᶻ t, sample l g z t ∂unitZ) S := fun _ hz hm =>
    arc_integralZ_finite (fun t ht => sample_h t (unitZ_set_k ▸ ht) hz hm)
      (fun _ _ => (lift_sample d.won hg).mono (subset_univ _))
  have age_h : Hol (age l) S := (d.here.stable w).clock.comp Hol.id.snd (fun _ h => h.2)
  have raws : Hol (raw l g a) S := (d.hol_trace w h).add (age_h.smul avg)
  have mask := (c.hol w _ d.bed).comp (Hol.id (U := S)).snd.fst (fun _ h => h.2.1)
  refine (mask.smul raws).congr ?_
  intro z hz
  have badge := ((d.won.rays l).here d.cap ((d.here.stable w).tube hz.2)).badge
  rw [valve_eq, Flight.fee, badge, mul_one]

end Pass

end Flight
end

open scoped DPrice

open ZoomCalc Spool Set T.Glide
variable [Zoom]

/-! ## Tapers -/

def veil (p : ℝ) (b x : K) : K :=
  K.smoothTransition ((b - x) / mon p)

namespace veil
variable {p : ℝ} {b x : K}

theorem zero (h : b ≤ x) : veil p b x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (mon_pos _).le)

theorem one (h : x ≤ b - mon p) : veil p b x = 1 :=
  K.smoothTransition.one_of_one_le ((one_le_div (mon_pos _)).mpr (by linarith))

theorem price : Price 0 (veil p b x) :=
  Price.smoothTransition _

theorem lifts : Lifts (veil p b) :=
  (((LiftsOn.const _).sub .id).div (.const _) (fun _ _ => (mon_pos _).ne')).smoothTransition

theorem hol [ElemTheory] : Hol (veil p b) (disc p x) := by
  apply (hol_smoothTransition ((b - x) / mon p)).comp (f := fun z => (b - z) / mon p)
  · simp only [div_eq_mul_inv]
    exact ((Hol.const _).sub .id).mul (.const _)
  · intro z (hz : High p (z - x))
    simp only [mem_disc, ← sub_div, sub_sub_sub_cancel_left]
    exact (hz.sub_symm.div (ExactPrice.mon p).low).mono (sub_self _).ge

end veil

variable [Request] [Design] [Forecast]

def trim (c : Chance) (x : K) : K :=
  1 - veil c.beamWidth (-1e-8 * c.boxEnd) x

namespace trim
variable {c : Chance} {x : K}

theorem lifts : Lifts (trim c) :=
  (LiftsOn.const _).sub veil.lifts

theorem price : Price 0 (trim c x) :=
  Price.one.sub veil.price

theorem hol [ElemTheory] (v : c.Valid) (m w) :
    Hol (trim c) (disc (c.normalWidth m w x) x) :=
  (Hol.const _).sub (veil.hol.mono
    (disc_anti (v.room.beam_lo.le.trans (v.room.normal_ge ..))))

theorem one (fr : c.FrontRow x) : trim c x = 1 := by
  have e : 0 ≤ c.boxEnd := (mon_pos _).le
  have h := (Fuzzy.neg fr).two_mul (by linarith only [e])
  rw [trim, veil.zero (by linarith), sub_zero]

theorem bottom (h : trim c x ≠ 0) : Chance.fog (-1e-8 * c.boxEnd) x := by
  let lo := -1e-8 * c.boxEnd
  have le : lo - mon c.beamWidth ≤ x := by
    by_contra! k
    exact h (sub_eq_zero.mpr (veil.one k.le).symm)
  have i : Fuzzy lo (lo - mon c.beamWidth) := by
    apply (Fuzzy.refl lo).perturb_right c.bed_price_lo.low
    rw [sub_right_comm, sub_self, zero_sub]
    dprice c.y.pos []
  exact i.trans_right le

end trim

variable {f : Gateway} {q : Place} {n : ℕ} {l : f.Leaf} {k : ℤ}

namespace Flight

def taper (c : Chance) (x : K) :=
  trim c x * veil c.beamWidth c.bedTop x

theorem covered [ElemTheory] (v : f.c.Valid) : Cover f (taper f.c) where
  price _ := (trim.price.mul veil.price).mono (zero_add _).ge
  lifts := trim.lifts.mul veil.lifts
  hol _ _ _ := (trim.hol v ..).mul (veil.hol.mono
    (disc_anti (v.room.beam_lo.le.trans (v.room.normal_ge ..))))
  bed _ h := by
    obtain ⟨b, t⟩ := mul_ne_zero_iff.mp h
    refine ⟨trim.bottom b, Fuzzy.of_le (le_of_not_ge fun k => t (veil.zero k))⟩
  one p fr := by
    have small : mon f.c.beamWidth ≤ f.c.bedTop / 2 := by
      have high : High (f.c.ω * 0.272) (mon f.c.beamWidth) := by dprice f.c.y.pos []
      have h0 : 0 ≤ f.c.bedTop / 2 := div_nonneg (mon_pos _).le (by norm_num)
      exact (lt_of_abs_lt (by rw [← abs_of_nonneg h0]; exact high.abs_lt (by dprice f.c.y.pos []))).le
    have e : 0 < f.c.bedTop := mon_pos _
    rw [taper, trim.one fr, veil.one (by linarith only [p.here.top, small, e]), mul_one]

/-! ## Where a D beam can contribute -/

open Register

abbrev Beam (l : f.Leaf) (k : ℤ) (n : ℕ) (q : Place) : Prop :=
  f.road.LiveAt n (.beam l k) q.1.1 q.2.1 q.2.2

structure Pennant (l : f.Leaf) (t y : K) : Prop where
  outer : f.road.Heard l.1 t y
  inner : l.2 = f.register.mark → ∀ i, f.pay.coupon l.1 i ≠ 0 → (f.front i).Inner f.c (t, y)

theorem Pennant.beam (h : Pennant l q.1.1 q.2.2) (w : f.Won)
    (a : f.pay.Allowed n (.beam l k))
    (t : (f.arrow l).tube n q.2) : Beam l k n q :=
  Road.live_beam (R := f.road) l k (w.braided ..) a.cost t h.outer h.inner

theorem beam_leading (nz : k ≠ 0) : (Label.beam l k).D l ≠ 0 := by simp [nz]

theorem pennant (h : Beam l k n q) (nz : k ≠ 0) : Pennant l q.1.1 q.2.2 where
  outer _ := h.coupon (beam_leading nz)
  inner eq i hi := h.inner (by
    rw [Road.beam_coupon, ite_eq_left eq, Finsupp.smul_apply]
    exact smul_ne_zero nz hi)

theorem Pennant.step {t y z} (h : Pennant l t y) (hz : Price f.c.flagFee (z - y)) :
    Pennant l t z := by
  have m : (t, z) ∈ f.c.gateBall (t, y) :=
    ⟨by dsimp only; rw [sub_self]; exact .zero, hz⟩
  exact ⟨fun i hi => (h.outer i hi).move m,
    fun e i hi => (h.inner e i hi).move m⟩

theorem Pennant.deck {t y z} (h : Pennant l t y) (w : f.Won)
    (hz : f.c.DeckY (z - y)) : Pennant l t z := by
  have m : Turn (f.c.y.time.inherited * 0) := by
    rw [Turn, mul_zero, zero_div]; exact IntK.zero
  exact ⟨fun i hi => by simpa using (h.outer i hi).deck (w.orchestra.valid i) m hz,
    fun e i hi => by simpa using (h.inner e i hi).deck (w.orchestra.valid i) m hz⟩

namespace Pass
variable (d : Pass l n q)
include d

theorem pennant_iff {u} (hu : u ∈ span l q) :
    Pennant l q.1.1 (visit l q u).2.2 ↔ Pennant l q.1.1 q.2.2 := by
  have a : Price f.c.flagFee ((visit l q u).2.2 - q.2.2) :=
    (d.here.path hu).travel.mono (by eprice [f.c.y.pos])
  exact ⟨fun h => h.step a.sub_symm, fun h => h.step a⟩

theorem beam_iff (nz : k ≠ 0) {u} (hu : u ∈ span l q) :
    Beam l k n (visit l q u) ↔ Beam l k n q :=
  ⟨fun a => ((d.pennant_iff hu).mp (pennant a nz)).beam d.won a.toAllowed d.tube,
    fun a => Pennant.beam
      ((d.pennant_iff hu).mpr (pennant a nz)) d.won a.toAllowed (d.along hu).tube⟩

theorem act (a : f.road.Act q.2.1) {u} (hu : u ∈ span l q) :
    f.road.Act (visit l q u).2.1 :=
  ⟨(d.along hu).bed, (d.here.path hu).active a.2⟩

theorem front (s : f.c.DeckY (q.2.2 - f.start l)) : f.c.FrontRow q.2.1 := by
  have eq : visit l q 0 = q := by
    convert d.endpt using 2
    exact (d.here.start s).symm
  have h : ¬ f.c.Transverse f.center q.2.1 := by
    simpa only [eq] using (show ¬ f.c.Transverse f.center (visit l q 0).2.1 from d.here.turn)
  exact Fuzzy.trans_right (Kiosk.Middle.center f.toKiosk).front
    (le_of_not_ge fun le => h (.inl le))

end Pass

variable [ElemTheory]

theorem launch_eq (v : f.c.Valid) (w : f.Won) (cap : n ≤ f.c.wall)
    {g : Tape} (hg : ∀ q, g q ≠ 0 → (f.arrow l).tube n q.2)
    {a : EndData} (ha : f.road.LaunchAt n l a) (u x) :
    valve (taper f.c) l (g, a) (u, x, f.start l) = a (u, x) := by
  have sa (z) (h : a z ≠ 0) : (f.arrow l).tube n (z.2, f.start l) :=
    (ha.live h).tube (beam_leading one_ne_zero)
  by_cases d : Pass l n (u, x, f.start l)
  · have deck : f.c.DeckY (f.start l - f.start l) := by rw [sub_self]; exact deck_zero
    exact d.launch deck ((covered v).one d (d.front deck))
  · exact Eq.trans
      (not_ne_iff.mp fun h => d ((covered v).passes w cap hg sa h))
      (not_ne_iff.mp fun h => d ⟨w, cap, sa _ h, ha.bed h⟩).symm

end Flight
open Flight

/-! ## Lifting data through the primitive -/

section
variable {T R : Type} [Reps T R]

abbrev sky (l : f.Leaf) : Valve :=
  valve (taper f.c) l

structure FlightPlan (d : Team f T) (i : T → f.Leaf) : Prop where
  labels (t) : ∃ k, k ≠ 0 ∧ d.label t = .beam (i t) k
  lifts : Lifts i

theorem exists_plan [Nonempty T] (d : Team f T) (p : ∀ t, (d.label t).PureD) :
    ∃ i, FlightPlan d i := by
  obtain ⟨l, _⟩ := p (Classical.ofNonempty)
  have : Nonempty f.Leaf := ⟨l⟩
  obtain ⟨i, k, li, -, e⟩ := d.labels.label_leaf
  exact ⟨i, fun t => ⟨_, e t trivial (p t)⟩, li⟩

structure Supplies (d : Team f T) (i : T → f.Leaf) (a : T → EndData) : Prop where
  launch (t) : f.road.LaunchAt d.n (i t) (a t)
  constant {t} : d.gig.straight t → Constant (a t)
  lifts : Lifts (Function.uncurry a)

namespace FlightPlan

variable {d : Team f T} {i : T → f.Leaf} (p : FlightPlan d i)
  {t : T}
include p
theorem pure (t) : (d.label t).PureD := ⟨_, p.labels t⟩

theorem side (t) : (d.label t).side = true := by
  simp [Register.Label.side, (p.pure t).d]

theorem supplies : Supplies d i d.a where
  launch t := by
    obtain ⟨_, nz, e⟩ := p.labels t
    exact (d.input t).launch nz e
  constant st := st.2.2
  lifts := d.lift_a

theorem pass (h : d.gig.hall.Live t q) : Pass (i t) d.n q := by
  obtain ⟨_, nz, e⟩ := p.labels t
  exact ⟨d.won, d.cap, h.pays.tube
    (by change (d.label t).D _ ≠ 0; rw [e]; exact beam_leading nz), h.bed⟩

variable [ElemTheory] {g : T → Tape}

theorem launch (b : d.gig.M.Lit g) (t u x) :
    sky (i t) (g t, d.a t) (u, x, f.start (i t)) = d.a t (u, x) :=
  launch_eq d.valid d.won d.cap (fun _ h => (p.pass (b.awake h)).tube)
    (p.supplies.launch t) u x

variable {a : T → EndData} (s : Supplies d i a)
include s

theorem live (b : d.gig.M.Lit g) (h : sky (i t) (g t, a t) q ≠ 0) :
    d.gig.hall.Live t q := by
  have c := covered d.valid
  have z : Pass (i t) d.n q :=
    c.passes d.won d.cap (fun _ n => (p.pass (b.awake n)).tube)
      (fun _ n => ((s.launch t).live n).tube (beam_leading one_ne_zero)) h
  obtain ⟨k, nz, e⟩ := p.labels t
  change d.gig.hall.label t = _ at e
  refine ⟨z.bed, ?_, trivial⟩
  rw [e]
  rcases (Flight.source h).2.2 with ha | ⟨u, hu, hg⟩
  · have a0 : Beam (i t) 1 d.n (q.1, (foot (i t) q).2, f.start (i t)) :=
      (s.launch t).live ha
    have flag := (pennant a0 one_ne_zero).deck d.won z.here.launch
    have here := (z.pennant_iff zero_mem).mp flag
    exact here.beam d.won (by rw [← e]; exact (d.input t).allowed) z.tube
  · have w := (b.awake hg).pays
    rw [e] at w
    exact (z.beam_iff nz (in_span hu)).mp w

variable [IntegrationTheory] [GenericAPI.FubiniTheory] [GenericAPI.BoundTheory]

theorem flow :
    Flow f.c d.gig.M (fun t => sky (i t)) (0.034 * f.c.ω) a where
  clean {g} b := by
    have c := covered d.valid
    refine Gig.lit ?_
      (lifts_family d.won c p.lifts (Gig.lifts b) s.lifts)
      ?_ (fun _ _ h => p.live s b h)
    · intro t q h w k
      have z := p.pass h
      refine z.hol c (s.launch t) (Gig.lift b t) ?_
      intro u hu
      apply b.hood
      cases w
      · trivial
      · exact ⟨k.1, z.act k.2 (in_span hu)⟩
    · intro t q u y h mv
      have z := p.pass h
      refine z.match_eq mv.deck ?_ ?_
      · rcases mv with k | k
        · exact (s.launch t).period k.1
        · rintro ⟨p, x⟩
          simpa using s.constant k.1.1 (p + u) p x
      · intro w hw
        exact b.move (mv.imp_right fun k => ⟨⟨k.1.1, z.act k.1.2 (in_span hw)⟩, k.2⟩)
  price {g t r} b y x q := by
    by_cases m : sky (i t) (g t, a t) q = 0
    · rw [m]; exact Price.zero
    exact (p.pass (p.live s b m)).price (covered d.valid) (Gig.lift b t)
      (fun _ _ => (y _).mono (by linarith only [pos f.c])) (x _)

end FlightPlan

theorem Supplies.zero (d : Team f T) (i : T → f.Leaf) : Supplies d i (fun _ => 0) where
  launch _ :=
    ⟨fun h => (h rfl).elim, fun h => (h rfl).elim, fun _ _ => .const _, fun _ _ => rfl⟩
  constant _ _ _ _ := rfl
  lifts := .const 0

/-! ## Blue solution -/

variable {Λp : KC} {d : Team f T} {i : T → f.Leaf}

abbrev Team.fly (d : Team f T) (Λp : KC) (t : T) := blue f.road Λp (d.label t)

abbrev Airborne (d : Team f T) (Λp : KC) (i : T → f.Leaf) :=
  Running d.gig.M (d.fly Λp) (fun t => sky (i t)) d.b d.a

section
variable [ArcTheory] [TransferTheory] [FilterTheory] [Bare.Theory] [SW.Theory]
variable [ElemTheory] [IntegrationTheory] [GenericAPI.BoundTheory]

theorem FlightPlan.fly [GenericAPI.FubiniTheory] (p : FlightPlan d i)
    (e : PureEngine d.gig.M (d.fly Λp)) :
    Airborne d Λp i (fun t => (d.fly Λp t).run (sky (i t)) (d.b t, d.a t)) :=
  e.solve e.whole d.lit (p.flow p.supplies) (p.flow (Supplies.zero ..)) d.rich

namespace Airborne

variable {h : T → Lane} (p : FlightPlan d i) (e : Airborne d Λp i h)
  {t : T}
include p e

omit [GenericAPI.BoundTheory] in
theorem test
    (pilot : d.gig.hall.Live t q → Pilot (d.fly Λp t) (i t) q)
    (front : f.c.FrontRow q.2.1) :
    ((d.fly Λp t).G q).test
      (f.c.lin (d.fly Λp t).Λ (d.fly Λp t).p (h t) q + d.b t q) = 0 := by
  by_cases l : d.gig.hall.Live t q
  · have a := p.pass l
    have k := Running.test e l 0 (by
      rw [e.read_eq, Pi.zero_apply, add_zero]
      exact a.transport (pilot l) (covered d.valid) front (Gig.lift e.source t)
        ⟨_, e.fluid.hol t q⟩)
    rw [(d.fly Λp t).lin_feed.map_zero, Pi.zero_apply, sub_zero] at k
    exact k
  · rw [lin_blank (d.fly Λp t) e.clean l, e.b_lit.blank l, add_zero]
    simp [Gauge.test, SW.test, SW.symm]

theorem act {r} (b : Cheap r (d.b t) f.road.Act) (a : Earn r (d.a t)) :
    Cheap r (h t) f.road.Act := by
  have c := covered d.valid
  have z := e.region (t := t) (Zone.act d.valid)
  change Region _ _ _ _ (0.034 * f.c.ω) at z
  refine e.paid z
    (Paid.mono b (by linarith only [pos f.c, e.freq_nn t])) ?_
  intro w le cheap q hq
  by_cases l : d.gig.hall.Live t q
  · rw [e.read_eq]
    have u := p.pass l
    exact u.price c (Gig.lift e.source t)
      (fun _ k => (cheap _ (u.act hq (in_span k))).mono (by linarith only [pos f.c]))
      ((a _).mono le)
  · rw [e.read.blank l]; exact Price.zero

theorem plays
    (pilot : ∀ ⦃t q⦄, d.gig.hall.Live t q → Pilot (d.fly Λp t) (i t) q) :
    d.Plays Λp h (fun _ _ => 0) := by
  refine ⟨Gig.lifts e.clean, fun _ => .const 0, fun t => ?_⟩
  have ne := (p.pure t).not_pureE
  exact {
    lane := e.clean.lane fun _ => trivial
    ends _ := EndE.zero _
    lifts := Gig.lift e.clean t
    lifts_z _ := .const 0
    slice q := by rw [p.side]; exact e.slice t q
    test q fr := by
      simp only [echo_zero, Pi.zero_apply, Finset.sum_const_zero, sub_zero, p.side]
      exact e.test p (t := t) (fun l => pilot l) fr
    trace pe := (ne pe).elim
    launch {l k} nz eq u x := by
      obtain ⟨_, _, k'⟩ := p.labels t
      rw [(Register.Label.beam_inj nz (eq.symm.trans k')).1]
      change (d.fly Λp t).read (h t) _ = _
      rw [e.read_eq]
      exact p.launch e.source t u x
    still := d.still e.clean
    glow := d.glow e.clean
    price b a := ⟨e.price b a, fun _ _ => Price.zero⟩
    act b a := ⟨e.act p b a, fun _ _ => Price.zero⟩
    half h := (h (p.pure t)).elim
    half_act h := (h (p.pure t)).elim
    quiet h := (h (p.pure t)).elim
    gap h := (h (p.pure t)).elim
    quiet_act h := (h (p.pure t)).elim
    outlet h := (h (p.pure t)).elim
    principal h := (ne h).elim
    short h := (ne h).elim
  }

end Airborne
end
end

/-! ## D estimates on the observed stage -/

variable {Λp : KC}

abbrev dark (r : Road) (Λp : KC) (ℓ : r.r.Label) :=
  grey r.c Λp true (r.momentum ℓ)

/-- k times the reference momentum. -/
def mark (r : Road) (l : r.r.Leaf) (k : ℤ) (q : Place) :=
  (k : KC) • mom r (.beam l 1) q

structure Ruler (f : Gateway) (Λp : KC) : Prop where
  valid : f.c.Valid
  won : f.Won
  lift : LiftsOn (fun q => (gauge f.c true q).E) (area f.road.Act)
  mixed {ℓ} {q : Place} : Here f.road ℓ q → ℓ.D ≠ 0 → ¬ℓ.PureD →
    (dark f.road Λp ℓ).MixedAt q
  many {ℓ} {q : Place} : Here f.road ℓ q → ℓ.D ≠ 0 → ¬ ℓ.Single →
    Low (-(1.999 * brassFee f.c)) (SW.sq (gauge f.c true q).u (mom f.road ℓ q))
  box {ℓ} {q : Place} : Here f.road ℓ q → ℓ.PureD →
    (blue f.road Λp ℓ).Box (f.road.hood .regular q) (0.034 * f.c.ω)
  ray {ℓ} {q : Place} {l : f.Leaf} {k : ℤ} : Here f.road ℓ q → k ≠ 0 → ℓ = .beam l k →
    Pilot (blue f.road Λp ℓ) l q ∧ mom f.road ℓ q = mark f.road l k q
  side {ℓ} {q : Place} {l : f.Leaf} {k : ℤ} :
    Here f.road ℓ q → k ≠ 0 → ℓ.D = Finsupp.single l k → ¬ℓ.PureD →
    Low (-brassFee f.c + 0.1 * f.c.ω) ((dark f.road Λp ℓ).B q) ∧
    Price (-1.1 * f.c.ω) (mom f.road ℓ q - mark f.road l k q) ∧
    SW.sq (gauge f.c true q).u (mark f.road l k q) = 0

variable {ℓ : f.register.Label} {h b : Lane} {p : ℝ}

theorem push_here (v : f.c.Valid) (w : f.Won) (a : Here f.road ℓ q) {z}
    (hz : z ∈ f.road.hood .regular q) : Here f.road ℓ z :=
  ⟨(Zone.act v).hood a.1 hz, w.live_hood v.room le_rfl hz a.2⟩

section
omit [Request] [Design] [Forecast]

private def liftStock {U V : Type} [Reps U V] (S : Set U) : Pit.Stock KC U where
  has g := LiftsOn g S
  zero := .const _
  add := LiftsOn.add
  neg := LiftsOn.neg
  one := .const _
  half := .const _
  mul := LiftsOn.mul

theorem lift_read {U V : Type} [Reps U V] {S : Set U} {E H : U → KM}
    (e : LiftsOn E S) (j : LiftsOn H S) :
    LiftsOn (fun x => Pit.read (E x) (H x)) S :=
  .pi ((liftStock S).read (fun _ _ => e.entry ..) (fun _ _ => j.entry ..))

end

theorem read_zero (c : Chance) (m : h q = 0) : readD c h q = 0 := by
  rw [readD, m]
  exact (Pit.linear_read _).map_zero

theorem polarized_zero (m : h q = 0) : polarized f.road l h q = 0 := by
  rw [polarized, read_zero _ m]
  exact (Pit.linear_write ..).map_zero

theorem write_mark (nz : k ≠ 0) :
    (gauge f.c true q).write (mark f.road l k q) (readD f.c h q) =
      polarized f.road l h q := by
  rw [mark, Gauge.write_smul _ (Int.cast_ne_zero.mpr nz)]
  rfl

theorem SingleCosts.pair (s : SingleCosts f.road ℓ l h b p) (nz : k ≠ 0)
    (a : Here f.road ℓ q) (j) :
    Price (p - 0.994 * brassFee f.c)
      (EE.pair ((gauge f.c true q).pols (mark f.road l k q) j) (b q)) := by
  rw [mark, Gauge.pols_smul _ (Int.cast_ne_zero.mpr nz)]
  exact s.pairings q a j

theorem SingleCosts.mono (s : SingleCosts f.road ℓ l h b p)
    {r} (le : r ≤ p) : SingleCosts f.road ℓ l h b r where
  price z hz := (s.price z hz).mono (sub_le_sub le le_rfl)
  pairings z hz j := (s.pairings z hz j).mono (sub_le_sub le le_rfl)
  launch pure z hz d := (s.launch pure z hz d).mono le
  lifts := s.lifts

variable [ArcTheory] [Bare.Theory] [SW.Theory]

private theorem many_step {m : Motor f.c} {S}
    (a : m.MixedAt q) (big : 1000 * f.c.ω ≤ m.ν) (room : Room f.c S)
    (gap : Low (-(1.999 * m.ν)) (SW.sq (m.G q).u (m.P q)))
    (mem : q ∈ S) (hol : Hol h S)
    (slice : (m.G q).slice (h q))
    (test : (m.G q).test (f.c.lin m.Λ m.p h q + b q) = 0)
    (hh : Paid S (p - 0.001 * f.c.ω) h)
    (pb : Price (p - 1.999 * m.ν) (b q)) :
    Price p (h q) := by
  rw [(a.off_test a.mode (Low.ne_zero gap) slice (room.spot hol mem) a.hol _).mp test]
  have t := room.tail a.toBaseAt mem hol hh
  exact (a.off gap (b := b + m.tail h)
    (pb.add (t.mono (by linarith only [big, a.pos])))).mono (by linarith only)

namespace Ruler

variable (r : Ruler f Λp) (d : Driven f.road ℓ Λp h b)
include r d

private theorem plural (nd : ℓ.D ≠ 0) (nm : ¬ ℓ.Single)
    (pb : ∀ q, Here f.road ℓ q → Price (p - 1.999 * brassFee f.c) (b q)) :
    Cheap p h f.road.Act := by
  refine Paid.boost (S := area f.road.Act) d.rich
    (mul_pos (by norm_num : (0 : ℝ) < 0.001) (pos f.c)) ?_
  intro x le ph q aq
  by_cases z : h q = 0
  · exact z ▸ Price.zero
  have a : Here f.road ℓ q := ⟨aq, d.live q aq z⟩
  exact many_step (f := f) (b := b) (r.mixed a nd (fun j => nm j.single)) (big _)
    (Timing.room r.valid a.1.1) (r.many a nd nm) Road.hood_self (d.hol q aq)
    (d.slice q a) (d.test q a)
    (fun _ hz => ph _ ((Zone.act r.valid).hood a.1 hz))
    ((pb q a).mono (sub_le_sub le le_rfl))

variable (s : SingleCosts f.road ℓ l h b p) (nz : k ≠ 0)
    (ph : Cheap (p - 0.001 * f.c.ω) h f.road.Act)
include s nz ph

private theorem oblique (np : ¬ ℓ.PureD) (hd : ℓ.D = Finsupp.single l k)
    (a : Here f.road ℓ q) :
    Price p (h q) ∧ Price (p + 0.4 * brassFee f.c) (h q - polarized f.road l h q) := by
  obtain ⟨g, n, nu⟩ := r.side a nz hd np
  have t : (dark f.road Λp ℓ).Tests q (mark f.road l k q) h b p :=
    ⟨d.slice q a, d.test q a, s.price q a, s.pair nz a⟩
  rw [← write_mark nz]
  exact (r.mixed a (by simpa [hd]) np).sharp (big _)
    (Timing.room r.valid a.1.1) Road.hood_self g n nu (d.hol q a.1)
    (fun _ hz => ph _ ((Zone.act r.valid).hood a.1 hz)) t

section
variable (e : ℓ = .beam l k)
include e

private theorem step (a : Here f.road ℓ q) :
    Price (p + 0.4 * brassFee f.c)
      (h q - (blue f.road Λp ℓ).write ((blue f.road Λp ℓ).read h) q) ∧
    Price (p - 0.035 * f.c.ω)
      ((blue f.road Λp ℓ).wind ((blue f.road Λp ℓ).read h) q) := by
  let m := blue f.road Λp ℓ
  have test {z} (az : Here f.road ℓ z) : m.Tests z (m.P z) h b p := by
    rw [show m.P z = _ from (r.ray az nz e).2]
    exact ⟨d.slice z az, d.test z az, s.price z az, s.pair nz az⟩
  obtain ⟨c, w⟩ := (r.box a ⟨_, _, nz, e⟩).sharp (big _) (d.hol q a.1)
    (p := p) (fun _ hz => ph _ ((Zone.act r.valid).hood a.1 hz))
    (fun _ hz => test (push_here r.valid r.won a hz))
  exact ⟨c q Road.hood_self, w q Road.hood_self⟩

variable [IntegrationTheory]

omit d s ph [ArcTheory] [Bare.Theory] [SW.Theory] [IntegrationTheory] in
private theorem pass (a : Here f.road ℓ q) : Pass l f.c.wall q :=
  ⟨r.won, le_rfl, a.2.tube (by rw [e]; exact beam_leading nz), a.1.1⟩

omit r d s ph [ArcTheory] [Bare.Theory] [SW.Theory] [IntegrationTheory] in
private theorem along (z : Pass l f.c.wall q) (aq : f.road.Act q.2.1)
    {u} (hu : u ∈ span l q) :
    Here f.road ℓ (visit l q u) ↔ Here f.road ℓ q := by
  rw [Here, Here, and_iff_right (z.act aq hu), and_iff_right aq, e]
  exact z.beam_iff nz hu

private theorem fare (a : Here f.road ℓ q) :
    Price (p + 0.001 * f.c.ω) (readD f.c h q - readD f.c h (visit l q 0)) := by
  let m := blue f.road Λp ℓ
  have pu : ℓ.PureD := ⟨_, _, nz, e⟩
  have z := r.pass nz e a
  have near : MapsTo (visit l q) (span l q) {x | Here f.road ℓ x} :=
    fun _ hu => (along nz e z a.1 hu).mpr a
  have lift : LiftsOn (readD f.c h) {x | Here f.road ℓ x} :=
    lift_read (r.lift.mono (fun _ hx => hx.1)) (s.lifts pu)
  refine (z.sharp (m := m) (fun u hu => (r.ray (near hu) nz e).1)
    ?_ (lift.comp (lift_visit r.won (.const l) (.const q) .id) near)
    (fun u hu => (r.step d s nz ph e (near hu)).2)).mono
    (by linarith only [pos f.c])
  intro u hu
  have g := r.box (near hu) pu
  exact g.spot (g.read (d.hol _ (near hu).1)) Road.hood_self

private theorem direct (a : Here f.road ℓ q) :
    Price p (h q) ∧ Price (p + 0.4 * brassFee f.c) (h q - polarized f.road l h q) := by
  have pu : ℓ.PureD := ⟨_, _, nz, e⟩
  have z := r.pass nz e a
  have launch := s.launch pu _ ((along nz e z a.1 zero_mem).mpr a) z.here.launch
  have move := r.fare d s nz ph e a
  have y : Price p (readD f.c h q) := by
    simpa using (move.mono (by linarith only [pos f.c])).add launch
  let m := blue f.road Λp ℓ
  have here := (r.box a pu).rate q Road.hood_self
  have x := (r.step d s nz ph e a).1
  constructor
  · simpa [m] using
      (x.mono (by linarith only [pos f.c, big f.c])).add
        (here.write (y := m.read h) y)
  · rw [← write_mark nz, ← (r.ray a nz e).2]
    exact x

private theorem through (aq : f.road.Act q.2.1)
    (t : (f.arrow l).tube f.c.wall q.2) :
    Price (p + 0.001 * f.c.ω) (readD f.c h q - readD f.c h (visit l q 0)) := by
  by_cases a : Here f.road ℓ q
  · exact r.fare d s nz ph e a
  have z : Pass l f.c.wall q := ⟨r.won, le_rfl, t, aq.1⟩
  have zero {x : Place} (h0 : f.road.Act x.2.1) (k : ¬ Here f.road ℓ x) :
      readD f.c h x = 0 :=
    read_zero _ (not_ne_iff.mp (fun m => k ⟨h0, d.live x h0 m⟩))
  rw [zero aq a, zero (z.act aq zero_mem)
      (mt (along nz e z aq zero_mem).mp a), sub_zero]
  exact Price.zero

end

variable [IntegrationTheory]

omit r d s nz ph [ArcTheory] [Bare.Theory] [SW.Theory] [IntegrationTheory] in
private theorem as_beam (hd : ℓ.D = Finsupp.single l k)
    (pu : ℓ.PureD) : ℓ = .beam l k :=
  Register.Label.ext hd
    (Register.Label.pureD_iff.mp pu).2.1 (Register.Label.pureD_iff.mp pu).2.2

private theorem once (hd : ℓ.D = Finsupp.single l k) (aq : f.road.Act q.2.1) :
    Price p (h q) ∧ Price (p + 0.4 * brassFee f.c) (h q - polarized f.road l h q) := by
  by_cases a : h q = 0
  · rw [polarized_zero a, a, sub_zero]
    exact ⟨.zero, .zero⟩
  have m : Here f.road ℓ q := ⟨aq, d.live q aq a⟩
  by_cases pu : ℓ.PureD
  · exact r.direct d s nz ph (as_beam hd pu) m
  · exact r.oblique d s nz ph pu hd m

omit d s nz ph
include r

theorem sharp : Sharp f Λp where
  many d := r.plural d
  single {ℓ h b p l k} d nz hd s := by
    have gain : 0 < 0.001 * f.c.ω := by linarith only [pos f.c]
    have price : Paid (area f.road.Act) p h := Paid.boost d.rich gain
      (fun _ le ph _ aq => (r.once d (s.mono le) nz ph hd aq).1)
    have old := price.mono (sub_le_self p gain.le)
    exact ⟨price, fun _ aq => (r.once d s nz old hd aq).2,
      fun pu _ => r.through d s nz old (as_beam hd pu)⟩

end Ruler

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.ED
