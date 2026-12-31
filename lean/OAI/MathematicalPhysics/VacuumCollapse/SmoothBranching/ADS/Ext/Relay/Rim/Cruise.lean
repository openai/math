module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Aim

/-!
# Short courses in the pockets

Having aimed and tuned, we analyze the actual cap shots (ADS rgeo
and cf. dann). The setting is given by `Ride.Sails`: usable shots
with positions still in a pocket chart, phase staying reasonably
small (which we then improve). Also the pilots calibrate bending,
and we have metric jet estimates for stability.

This file:

* One shot. Momentum estimates; trajectory close to the simple
  parabola with calibrated bend.
* Two shots. Duhamel estimate directly in pocket variables. This
  will also be our way to access the *Jacobian* (fixed time).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped KSize KSolve
open DSL Ultra ZoomCalc ZoomCalc.BigZ Geod T.Glide
open ZoomCalc.Cart hiding uIcc
open scoped Matrix Short

variable [Zoom]

namespace Bounds
open Set

section
variable [GenericTheory] [IntegrationTheory]
variable {B R : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B R] [AddCommGroup R] [Module ℝ R] [RepsCart B R]

/-- Mean-value estimate with vector target. -/
theorem step {f : K → B} {a b c : K}
    (lift : LiftsOn f (uIcc a b))
    (h : ∀ x ∈ uIcc a b, ∃ y, HasDifZ f x 1 y ∧ size y ≤ c) :
    size (f b - f a) ≤ c * |b-a| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, size_sub_rev]
    rw [uIcc_comm] at lift h
    exact this lift h (le_of_not_ge hab)
  rcases hab.eq_or_lt with rfl|hab
  · rw [sub_self, size_zero, sub_self, abs_zero, mul_zero]
  rw [uIcc_of_le hab.le] at lift h
  choose! df hd hy using h
  have hc := (size_nonneg _).trans (hy a (left_mem_Icc.mpr hab.le))
  rw [← size_coord, map_sub]
  refine size_vector_le (mul_nonneg hc (abs_nonneg _)) fun i => ?_
  obtain ⟨x, hx, e⟩ := mean_valueZ hab (lift.coord.apply i) (f' := fun x => coord (df x) i)
    (fun t ht => ((hd t (Ioo_subset_Icc_self ht)).linear coord.toLinearMap).apply i)
  rw [Pi.sub_apply, e, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_apply_le_size _ _).trans (by rw [size_coord]; exact hy x (Ioo_subset_Icc_self hx))

/-- Bootstrap on a short interval. -/
theorem bootstrap {f : K → B} {a b c M : K} (hM : 0 ≤ M) (hs : M * |b-a| ≤ 1/2)
    (ha : size (f a) ≤ c) (lf : LiftsOn f (uIcc a b))
    (h : ∀ t ∈ uIcc a b, ∃ y, HasDifZ f t 1 y ∧
      ∀ A, c ≤ A → size (f t) ≤ A → size y ≤ M * A) :
    size (f b - f a) ≤ M * (2*c) * |b-a| := by
  have cp : CompactZ (uIcc a b) := by
    rw [← boxZ_set_k]
    exact MeasureZ.Finite.compact_set
  obtain ⟨t, ht, hf⟩ := cp.exists_isMaxOn (nonempty_uIcc) (lifts_size.comp lf (mapsTo_univ ..))
  let A := max c (size (f t))
  have st (x) (hx : x ∈ uIcc a b) : size (f x - f a) ≤ M * A * |x-a| := by
    have sub := uIcc_subset_uIcc_left hx
    apply step (lf.mono sub)
    intro r hr
    obtain ⟨y, dy, sy⟩ := h r (sub hr)
    exact ⟨y, dy, sy A (le_max_left ..) ((hf (sub hr)).trans (le_max_right ..))⟩
  have e : A ≤ 2*c := by
    have ht' : |t-a| ≤ |b-a| := by ksolve [mem_uIcc.mp ht]
    unfold A at *
    ksize [ha, hM, hs, ht', st t ht]
  exact (st _ right_mem_uIcc).trans (by gcongr)

end
variable [GenericTheory] [IntegrationTheory]

theorem parabolic {f v : K → K} {a b c d : K}
    (hl : LiftsOn f (uIcc a b)) (hd : ∀ t ∈ uIcc a b, HasDifZ f t 1 (v t))
    (he : ∀ t ∈ uIcc a b, |v t + d*t| ≤ c) :
    |f b - f a + d / 2 * (b^2-a^2)| ≤ c * |b-a| := by
  rw [mul_sub, sub_add_sub_comm, sq, sq, ← show ∀ x : K, size x = |x| from fun x => by ksize []]
  apply step (hl.add ((LiftsOn.const (d/2)).mul (LiftsOn.id.mul LiftsOn.id)))
  intro x hx
  have g := HasDifZ.id (x := x) (v := 1)
  refine ⟨_, (hd x hx).add ((g.mul g).const_smul (d/2)), ?_⟩
  rw [smul_eq_mul]
  ksize [he x hx]

end Bounds

open Set
variable [Request] [Design] [Block] {p : Park} {i : Seat}

namespace Park.Time
variable {s t u : K}

theorem segment (hs : p.Time s) (ht : p.Time t) (hu : u ∈ uIcc s t) : p.Time u := by
  unfold Park.Time at *
  ksolve [hs, ht, mem_uIcc.mp hu]

end Park.Time

namespace Ride
variable (r : Ride p i)

/-- Usable pocket law, with rough control of the track.
We refine the estimates with the law. -/
structure Sails : Prop extends r.Trained where
  launch {l} : p.Label l → r.Launches l
  cruises {l t} : p.Label l → p.Time t → r.f.Cruising (l, t)
  sea {l t} : p.Label l → p.Time t → p.Sea (r.f.pos (l, t))
  small {l t} : p.Label l → p.Time t → size (r.f.mom (l, t)) ≤ 3
  lift_phase : LiftsOn r.f.phase {a | p.Box a}
  lift_vel : LiftsOn r.f.vel {a | p.Box a}

namespace Sails
variable {r} (s : r.Sails) {l : Launch K} {t : K}
include s

theorem jet_well (hl : p.Label l) (ht : p.Time t) : (r.jet (r.f.pos (l, t))).Well (p.M 601) :=
  s.toTrained.well (s.sea hl ht)

theorem lifts (hl : p.Label l) {a b} (ha : p.Time a) (hb : p.Time b) :
    LiftsOn (fun t => r.f.phase (l, t)) (uIcc a b) :=
  s.lift_phase.comp ((LiftsOn.const _).pair LiftsOn.id) fun _ ht => ⟨hl, ha.segment hb ht⟩

theorem lifts_v (hl : p.Label l) {a b} (ha : p.Time a) (hb : p.Time b) :
    LiftsOn (fun t => r.f.vel (l, t)) (uIcc a b) :=
  s.lift_vel.comp ((LiftsOn.const _).pair LiftsOn.id) fun _ ht => ⟨hl, ha.segment hb ht⟩

theorem vel_rough [GenericTheory] (hl : p.Label l) (ht : p.Time t) :
    size (r.f.vel (l, t)) ≤ 20 :=
  ((s.jet_well hl ht).speed (r.f.mom (l, t))).trans (by ksolve [s.small hl ht])

variable [ArcTheory]

theorem dif_pos (hl : p.Label l) (ht : p.Time t) :
    HasDifZ (fun t => r.f.pos (l, t)) t 1 (r.f.vel (l, t)) := by
  have h := s.cruises hl ht
  rw [← h.speed]
  exact ((HasDifZ.const _).pair HasDifZ.id).comp h.hol_pos

theorem dif_vel (hl : p.Label l) (ht : p.Time t) :
    HasDifZ (fun t => r.f.vel (l, t)) t 1
      (- (r.jet (r.f.pos (l, t))).conn (r.f.vel (l, t))) := by
  have h := s.cruises hl ht
  change HasDifZ _ _ _ (- connection r.f.metric (r.f.pos (l, t)) (r.f.vel (l, t)))
  rw [← h.accel]
  exact ((HasDifZ.const _).pair HasDifZ.id).comp h.hol_vel

theorem dif_phase (hl : p.Label l) (ht : p.Time t) :
    HasDifZ (fun t => r.f.phase (l, t)) t 1
      ((r.jet (r.f.pos (l, t))).motor (r.f.mom (l, t))) := by
  have h := s.cruises hl ht
  have f := ((HasDifZ.const l).pair (HasDifZ.id (x:=t) (v:=1))).comp h.hol_mom
  rw [h.force] at f
  rw [jet, Gauge.motor_atPoint]
  exact (s.dif_pos hl ht).pair f

variable [GenericTheory] [IntegrationTheory]
variable (hl : p.Label l) (ht : p.Time t)
include hl ht

theorem pos_rough : size (r.f.pos (l, t) - p.start i l) ≤ p.ε 609 := by
  have u : LiftsOn (fun t => r.f.pos (l, t)) (uIcc 0 t) := (s.lifts hl p.time_zero ht).fst
  rw [← (s.launch hl).toSeated.pos]
  refine (Bounds.step (c := 20) u fun x hx => ?_).trans ?_
  swap
  · unfold Park.Time at ht
    ks p [ht]
  · have tm := p.time_zero.segment ht hx
    exact ⟨_, s.dif_pos hl tm, s.vel_rough hl tm⟩

theorem vel_close : size (r.f.vel (l, t) - r.v) ≤ p.ε 609 := by
  have f := Bounds.step (c := 1e5*p.M 601) (s.lifts_v hl p.time_zero ht) fun x hx =>
    let tm := p.time_zero.segment ht hx
    ⟨_, s.dif_vel hl tm,
      by rw [size_neg]; exact (s.jet_well hl tm).conn (s.vel_rough hl tm)⟩
  apply (size_sub_le_size_sub_add_size_sub _ (r.f.vel (l, 0)) _).trans
  unfold Park.Time at ht
  ks p [ht, (s.launch hl).vel, f]

theorem mom_step {v} (hv : p.Time v) :
    size (r.f.mom (l, t) - r.f.mom (l, v)) ≤ 4000 * p.M 601 * |t-v| := by
  have u : LiftsOn (fun t => r.f.mom (l, t)) (uIcc v t) := (s.lifts hl hv ht).snd
  have f := Bounds.step (c := 4000*p.M 601) u fun x hx =>
    let tm := hv.segment ht hx
    ⟨_, (s.dif_phase hl tm).snd,
      (size_neg _).trans_le ((s.jet_well hl tm).push (s.vel_rough hl tm))⟩
  exact f

theorem mom_close : size (r.f.mom (l, t) - r.h) ≤ p.ε 609 := by
  have f := s.mom_step hl ht p.time_zero
  apply (size_sub_le_size_sub_add_size_sub _ (r.f.mom (l, 0)) _).trans
  unfold Park.Time at ht
  ks p [ht, (s.launch hl).mom, f]

variable [D.Geo.MeridianTheory]

theorem vel_vec : size (r.f.vel (l, t) - p.vec i) ≤ 2*p.ε 604 := by
  apply (size_sub_le_size_sub_add_size_sub _ r.v _).trans
  ks p [s.vel_close hl ht, s.setup.vec]

theorem vel_bound : size (r.f.vel (l, t)) ≤ 1.02 := by
  kv p [s.vel_close hl ht, s.setup.target.speed]

theorem vy : |r.f.vel (l, t) 3 - p.vy i| ≤ 2*p.ε 604 :=
  size_vector_le_iff.mp (s.vel_vec hl ht) _

theorem accel :
    |(r.jet (r.f.pos (l, t))).conn (r.f.vel (l, t)) 2 - p.accel i| ≤ p.ε 602 :=
  s.acceleration hl (s.sea hl ht) (by ks p [s.pos_rough hl ht]) (s.vel_vec hl ht)

/-- Depth velocity. -/
theorem vx : |r.f.vel (l, t) 2 + p.accel i * t| ≤ 20*p.ε 602 * p.L := by
  have u : LiftsOn (fun t => r.f.vel (l, t) 2 + p.accel i * t) (uIcc 0 t) :=
    ((s.lifts_v hl p.time_zero ht).apply 2).add ((LiftsOn.const _).mul LiftsOn.id)
  have f := Bounds.step (c := p.ε 602) u fun x hx =>
    let tm := p.time_zero.segment ht hx
    ⟨_, ((s.dif_vel hl tm).apply 2).add (HasDifZ.id.const_smul (p.accel i)), by
      rw [Pi.neg_apply, smul_eq_mul, mul_one]
      ksize [s.accel hl tm]⟩
  unfold Park.Time at ht
  kv p [f, (s.launch hl).tangent, ht]

/-- Position secant in pocket coordinates. -/
theorem secant {u} (hu : p.Time u) :
    size (r.f.pos (l, t) - r.f.pos (l, u) - (t-u) • p.vec i) ≤ 2*p.ε 604 * |t-u| := by
  rw [sub_smul, sub_sub_sub_comm]
  have f : LiftsOn (fun t => r.f.pos (l, t) - t • p.vec i) (uIcc u t) :=
    (s.lifts hl hu ht).fst.sub (LiftsOn.id.smul (LiftsOn.const _))
  apply Bounds.step f
  intro x hx
  have tm := hu.segment ht hx
  refine ⟨_, (s.dif_pos hl tm).sub (HasDifZ.id.smul (HasDifZ.const _)), ?_⟩
  simpa using s.vel_vec hl tm

/-- The depth parabola. -/
theorem secant_x {u} (hu : p.Time u) :
    |r.f.pos (l, t) 2 - r.f.pos (l, u) 2 + p.accel i / 2 * (t^2-u^2)| ≤
      20*p.ε 602 * p.L * |t-u| := by
  exact Bounds.parabolic ((s.lifts hl hu ht).fst.apply 2)
    (v := fun t => r.f.vel (l, t) 2)
    (fun _ hx => (s.dif_pos hl (hu.segment ht hx)).apply 2)
    (fun _ hx => s.vx hl (hu.segment ht hx))

theorem depth :
    |r.f.pos (l, t) 2 - l 2 + p.accel i / 2 * t^2| ≤ p.ε 601 * p.L^2 := by
  have h := s.secant_x hl ht p.time_zero
  rw [(s.launch hl).toSeated.pos, Park.start_depth] at h
  unfold Park.Time at ht
  ks p [h, ht]

theorem latitude :
    |r.f.pos (l, t) 3 - p.y i - t * p.vy i| ≤ p.ε 603 * p.L := by
  have h := size_vector_le_iff.mp (s.secant hl ht p.time_zero) 3
  rw [(s.launch hl).toSeated.pos, Pi.sub_apply, Pi.sub_apply, Park.start_last, sub_zero] at h
  apply h.trans
  unfold Park.Time at ht
  ks p [ht]

end Sails

/-! ## Stability

We compare trajectories of the same park with the same launch
latitude. We can include arbitrary translations in the first two
pocket coordinates: this is convenient e.g. for comparing to
immutable corners, or differentiating in those variables. It will
also let us compare under a deck shift (where the overlap will be
exact).

We run the stability argument on the two solutions directly. Going
to pocket variables first thus has two benefits: the estimates are
mild enough with no need for a scaling argument on the phase
space; and the comparisons don't need us to rig the Cartesian
equations to account for a motion.
-/

variable {j : Seat} (r' : Ride p j)

/-- Matching up to error E (throughout translated pocket coordinates).
`S` is added on the right (second ride) to obtain the left coordinates. -/
structure Overlap (S : K4) (E : K) : Prop where
  radial : S 2 = 0
  lat : S 3 = 0
  y : p.y i = p.y j
  aim : size (r.h - r'.h) ≤ E
  jet {x} : p.Sea x → (r.jet (x + S)).Diff (r'.jet x) E

/-- Phase displacement (same shot time). -/
@[expose] def diff (S : K4) (l l' : Launch K) (t : K) :=
  r.f.phase (l, t) - (r'.f.phase (l', t) + (S, 0))

/-- Two rides, ready to compare on the box. -/
structure Alike (S : K4) (E : K) : Prop extends r.Overlap r' S E where
  left : r.Sails
  right : r'.Sails

variable {r r'} {S : K4} {E : K}
variable [GenericTheory]

theorem Overlap.mono (o : r.Overlap r' S E) {e} (h : E ≤ e) :
    r.Overlap r' S e :=
  ⟨o.radial, o.lat, o.y, o.aim.trans h, fun hx => (o.jet hx).mono h⟩

theorem Alike.mono (o : r.Alike r' S E) {e} (h : E ≤ e) :
    r.Alike r' S e :=
  ⟨o.toOverlap.mono h, o.left, o.right⟩

namespace Alike
variable (o : r.Alike r' S E)
include o

theorem nonneg : 0 ≤ E := (size_nonneg _).trans o.aim

omit [GenericTheory] in
theorem sea {x} (hx : p.Sea x) : p.Sea (x + S) := by
  unfold Park.Sea; rw [Pi.add_apply, o.radial, add_zero]; exact hx

theorem jets {x x'} (hx : p.Sea x) (hx' : p.Sea x') :
    (r.jet x).Diff (r'.jet x') (p.M 601 * size (x - (x' + S)) + E) :=
  (o.left.lip hx (o.sea hx')).trans (o.jet hx')

/-- Difference of RHS vectors, using inputs of size accuracy A. -/
theorem rhs {a b : Phase K} {A : K} (ha : p.Sea a.1) (hb : p.Sea b.1)
    (hv : size a.2 ≤ 3) (hv' : size b.2 ≤ 3) (he : E ≤ A)
    (hd : size (a - (b + (S, 0))) ≤ A) :
    size ((r.jet a.1).motor a.2 - (r'.jet b.1).motor b.2) ≤ p.M 602 * A := by

  rw [size_prod, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, add_zero,
    max_le_iff] at hd
  have nn := o.nonneg.trans he
  have h := (o.jets ha hb).mono (show _ ≤ 2 * p.M 601 * A by ks p [hd.1, he, nn])
  refine (h.motor (o.left.well ha) (o.right.well hb) hv hv' (by ks p [hd.2, nn])).trans ?_
  ks p [nn]

end Alike

/-- The initial discrepancy in pocket coordinates too is ≤ E. -/
structure Coin (r : Ride p i) (r' : Ride p j) (S : K4) (E : K) (l l' : Launch K) :
    Prop extends r.Alike r' S E where
  lab : p.Label l
  lab' : p.Label l'
  near : size (p.start i l - (p.start j l' + S)) ≤ E

namespace Coin
variable {l l' : Launch K} (c : r.Coin r' S E l l')
include c

theorem depth : |l 2 - l' 2| ≤ E := by
  have d := size_vector_le_iff.mp c.near 2
  rw [Pi.sub_apply, Pi.add_apply, c.radial, add_zero] at d
  exact d

theorem notch_inverse :
    size ((r.f.notch l).G - (r'.f.notch l').G) ≤ 2 * p.H * E := by
  have a := c.left.launch c.lab
  have b := c.right.launch c.lab'
  change size ((r.jet (r.f.begin l)).g⁻¹ - (r'.jet (r'.f.begin l')).g⁻¹) ≤ _
  rw [a.begin, b.begin]
  apply ((c.jets c.lab.sea c.lab'.sea).inv
    (c.left.well c.lab.sea) (c.right.well c.lab'.sea)).trans
  ks p [c.near, c.nonneg]

variable [D.Geo.MeridianTheory]

theorem notch_trial :
    size ((r.f.notch l).h - (r'.f.notch l').h) ≤ 2 * p.H * E := by
  rw [c.left.setup.hint, c.right.setup.hint, add_sub_add_comm,
    ← Pi.single_sub, ← mul_sub]
  apply (size_add_le ..).trans
  rw [size_single, size_mul]
  kv p [c.aim, c.depth]

theorem key : size ((r.f.notch l).key - (r'.f.notch l').key) ≤ 402 * p.H * E :=
  ((c.left.launch c.lab).tuned.diff_key (c.right.launch c.lab').tuned
    c.notch_trial c.notch_inverse).trans (by ksolve [])

variable [ArcTheory]

theorem init : size (r.diff r' S l l' 0) ≤ 402 * p.H * E := by
  have a := c.left.launch c.lab
  have b := c.right.launch c.lab'
  rw [diff, Flight.phase, Flight.phase, a.toSeated.pos, b.toSeated.pos, a.toReady.mom,
    b.toReady.mom, Prod.mk_add_mk, add_zero, Prod.mk_sub_mk]
  exact size_prod_le (c.near.trans (by ks p [c.nonneg])) c.key

variable [IntegrationTheory] {t : K} (ht : p.Time t)
include ht

/-- Duhamel estimate on the variation. -/
theorem variation :
    size (r.diff r' S l l' t - r.diff r' S l l' 0) ≤ p.ε 609 * E := by
  have lft : LiftsOn (r.diff r' S l l') (uIcc 0 t) :=
    (c.left.lifts c.lab p.time_zero ht).sub
      ((c.right.lifts c.lab' p.time_zero ht).add (LiftsOn.const _))
  have dyn := Bounds.bootstrap (M := p.M 602)
    (by ks p []) (by unfold Park.Time at ht; ks p [ht]) c.init lft

  refine (dyn ?_).trans ?_
  · intro x hx
    have tm := p.time_zero.segment ht hx
    have d := (c.left.dif_phase c.lab tm).sub
      ((c.right.dif_phase c.lab' tm).add (HasDifZ.const (S, (0 : K4))))
    rw [add_zero] at d
    exact ⟨_, d, fun A hA h => c.rhs
      (a := r.f.phase (l, x)) (b := r'.f.phase (l', x))
      (c.left.sea c.lab tm) (c.right.sea c.lab' tm)
      (c.left.small c.lab tm) (c.right.small c.lab' tm) (by ks p [hA, c.nonneg]) h⟩
  · unfold Park.Time at ht
    ks p [ht, c.nonneg]

theorem pos :
    size (r.f.pos (l, t) - (r'.f.pos (l', t)+S) - (p.start i l - (p.start j l' + S))) ≤
      p.ε 609 * E := by
  rw [← (c.left.launch c.lab).toSeated.pos, ← (c.right.launch c.lab').toSeated.pos]
  exact ((size_fst_le _).trans (c.variation ht) : size (r.diff r' S l l' t -
    r.diff r' S l l' 0).1 ≤ _)

theorem mom :
    size (r.f.mom (l, t) - r'.f.mom (l', t) - ((r.f.notch l).key - (r'.f.notch l').key)) ≤
      p.ε 609 * E := by
  rw [← (c.left.launch c.lab).toReady.mom, ← (c.right.launch c.lab').toReady.mom]
  have h := (size_snd_le _).trans (c.variation ht)
  rw [diff, diff, Prod.snd_sub, Prod.snd_sub, Prod.snd_sub, Prod.snd_add, Prod.snd_add] at h
  simp only [add_zero] at h
  exact h

theorem mom_size :
    size (r.f.mom (l, t) - r'.f.mom (l', t)) ≤ 403 * p.H * E := by
  have h := c.mom ht
  have h' := (size_le_size_sub_add _ _).trans (add_le_add h c.key)
  ks p [h', c.nonneg]

end Coin

variable [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {l l' : Launch K} {t u : K}

/-- Launch displacement, time displacement, and final spatial
displacement (all in pocket variables). -/
structure Span where
  W : K4
  s : K
  X : K4

namespace Span
variable (g : Span)

structure Estimate (p : Park) (i : Seat) (E : K) : Prop where
  secant : size (g.X - (g.W + g.s • p.vec i)) ≤
    p.ε 609 * max E (size g.W) + 2 * p.ε 604 * |g.s|
  lat : g.W 3 = 0
  pilot : p.Pilot
  nonneg : 0 ≤ E

omit [ArcTheory] [IntegrationTheory] in
private theorem vel (h : g.Estimate p i E) :
    |g.s| ≤ 2 * (size g.X + p.ε 609 * max E (size g.W)) := by
  have d := size_vector_le_iff.mp h.secant 3
  rw [Pi.sub_apply, Pi.add_apply, h.lat, zero_add, Pi.smul_apply, smul_eq_mul] at d
  have a : 0.99 ≤ p.vec i 3 := by change _ ≤ p.vy i; ksolve [h.pilot.vy i]
  ks p [d, a, abs_apply_le_size g.X 3]

variable {g}

omit [ArcTheory] [IntegrationTheory] in
theorem Estimate.depth (h : g.Estimate p i E) :
    size g.W ≤ 5 * (size g.X + p.ε 609 * E) := by
  have a : size (g.W + g.s • p.vec i) ≤ size g.X + (p.ε 609 * max E (size g.W) +
      2 * p.ε 604 * |g.s|) := by
    rw [add_comm (size _)]
    refine (size_le_size_sub_add _ g.X).trans (add_le_add ?_ le_rfl)
    rw [size_sub_rev]
    exact h.secant
  have b := size_sub_le (g.W + g.s • p.vec i) (g.s • p.vec i)
  rw [add_sub_cancel_right, size_smul] at b
  have d : size g.W ≤ size (g.W + g.s • p.vec i) + 1.1 * |g.s| := by
    ksolve [b, (h.pilot.target i).speed]
  ks p [a, d, vel _ h, size_nonneg g.X, h.nonneg]

omit [ArcTheory] [IntegrationTheory] in
theorem Estimate.time (h : g.Estimate p i E) :
    |g.s| ≤ 3 * (size g.X + p.ε 609 * E) := by
  ks p [vel _ h, h.depth, h.nonneg, size_nonneg g.X]

end Span

@[expose] def span (r : Ride p i) (r' : Ride p j) (S : K4) (a b : Coord K) : Span where
  W := p.start i a.1 - (p.start j b.1 + S)
  s := a.2 - b.2
  X := r.f.pos a - (r'.f.pos b + S)

theorem Alike.span_estimate (o : r.Alike r' S E) {a b} (ha : p.Box a) (hb : p.Box b) :
    (r.span r' S a b).Estimate p i E := by
  let g := r.span r' S a b
  refine ⟨?_, ?_, o.left.pilot, o.nonneg⟩
  · let w := r.f.pos (a.1, b.2)
    have coin : r.Coin r' S (max E (size g.W)) a.1 b.1 :=
      ⟨o.mono (le_max_left ..), ha.label, hb.label, le_max_right ..⟩
    have n := coin.pos hb.time
    rw [Prod.mk.eta] at n
    have m := o.left.secant ha.label ha.time hb.time
    rw [Prod.mk.eta] at m
    have eq : g.X - (g.W + g.s • p.vec i) =
        (w - (r'.f.pos b + S) - g.W) + (r.f.pos a - w - g.s • p.vec i) := by
      change r.f.pos a - (r'.f.pos b + S) - (g.W + g.s • p.vec i) = _
      abel
    rw [eq]
    exact (size_add_le ..).trans (add_le_add n m)
  · change (_ - (_ + S)) 3 = _
    rw [Pi.sub_apply, Pi.add_apply, Park.start_last, Park.start_last, o.lat, add_zero, o.y,
      sub_self]

namespace Sails
variable (s : r.Sails)
include s

omit [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem shift (rad : S 2 = 0) (lat : S 3 = 0) :
    r.Alike r S (p.ε 643 * size S) where
  radial := rad
  lat := lat
  y := rfl
  aim := by kv p []
  jet {x} hx := by
    have u := s.slide (x := x) (y := x+S) hx (by simp [rad]) (by simp [lat])
    rw [sub_add_cancel_left, size_neg] at u
    exact u.symm
  left := s
  right := s

omit [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem alike : r.Alike r 0 0 := by
  simpa only [size_zero, mul_zero] using s.shift (S := 0) rfl rfl

end Sails

omit [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
/-- If the shift is by the difference in launches with equal depth,
compare at a very small rate, proportional to the shift. -/
theorem coin_slide (s : r.Sails)
    (hl : p.Label l) (hl' : p.Label l') (hd : l 2 = l' 2) :
    let S := p.start i l - p.start i l'
    r.Coin r S (p.ε 643 * size S) l l' := by
  refine ⟨s.shift ?_ ?_, hl, hl', ?_⟩
  · rw [Pi.sub_apply, Park.start_depth, Park.start_depth, hd, sub_self]
  · rw [Pi.sub_apply, Park.start_last, Park.start_last, sub_self]
  · rw [add_sub_cancel, sub_self, size_zero]
    kv p []

end Ride

/-! ## Tangents -/

open Filter

namespace Bounds
variable [GenericTheory] {Y : Type} [AddCommGroup Y] [Module K Y] [Prices Y] [Arcs Y] [Cart Y]
omit [Request] [Design] [Block]

theorem near_size {ι : Type} {l : Filter ι} {f : ι → Y} {y : Y}
    (h : LimZ l f y) {r : K} (hr : 0 < r) : ∀ᶠ x in l, size (f x - y) < r := by
  obtain ⟨q, hq⟩ := exists_low hr.ne'
  filter_upwards [h.high q] with x hx
  ksolve [(high_size.mpr hx).abs_lt hq, hr]

theorem lim_size {ι : Type} {l : Filter ι} [l.NeBot] {f : ι → Y} {y : Y}
    (h : LimZ l f y) {r : K} (hr : ∀ᶠ x in l, size (f x) ≤ r) : size y ≤ r := by
  by_contra! h'
  obtain ⟨x, hx, b⟩ := (hr.and (near_size h (sub_pos.mpr h'))).exists
  rw [size_sub_rev] at b
  ksize [hx, b]

variable {X : Type} [Add X] [SMul K X]

theorem tangent {f : X → Y} {x v : X} {y z : Y} {r : K}
    (hf : HasDifZ f x v y)
    (h : ∀ᶠ t in nhdsZ (0 : K), size (f (x + t • v) - f x - t • z) ≤ |t| * r) :
    size (y - z) ≤ r := by
  apply lim_size (hf.limZ.sub (LimZ.const _))
  filter_upwards [h.filter_mono puncturedZ_le, eventually_ne_puncturedZ] with t ht hn
  nth_rw 1 [← inv_smul_smul₀ hn z]
  rw [← smul_sub, size_smul]
  rw [abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hn)]
  exact ht

theorem tangent_size {f : X → Y} {x v : X} {y : Y} {r : K}
    (hf : HasDifZ f x v y)
    (h : ∀ᶠ t in nhdsZ (0 : K), size (f (x + t • v) - f x) ≤ |t| * r) :
    size y ≤ r := by
  rw [← sub_zero y]
  exact tangent hf (by simpa)

end Bounds

variable [GenericTheory]

namespace Park

theorem Label.near {l} (hl : p.Label l) :
    ∀ᶠ x in nhdsZ l, p.Label x := by
  unfold Label at *
  filter_upwards [Bounds.near_size LimZ.id (sub_pos.mpr hl)] with x hx
  have h : |x 2 - l 2| ≤ size (x-l) := abs_apply_le_size (x-l) 2
  ksolve [hx, h]

theorem Label.line {l} (hl : p.Label l) (v : Launch K) :
    ∀ᶠ t in nhdsZ (0 : K), p.Label (l + t • v) :=
  (limZ_line l v).tendsto.eventually hl.near

theorem Time.near {t} (ht : p.Time t) :
    ∀ᶠ x in nhdsZ t, p.Time x := by
  unfold Time at *
  filter_upwards [Bounds.near_size LimZ.id (sub_pos.mpr ht)] with x hx
  ksize [hx]

theorem Box.near {a} (ha : p.Box a) :
    ∀ᶠ b in nhdsZ a, p.Box b := by
  filter_upwards [LimZ.id.fst.tendsto.eventually ha.label.near,
    LimZ.id.snd.tendsto.eventually ha.time.near] with x hx hy
  exact ⟨hx, hy⟩

end Park

namespace Launch
omit [Request] [Design] [Block]

theorem pack_size (l : Launch K) : size (pack l 0) = size l := by
  apply le_antisymm
  · apply size_vector_le_iff.mpr
    refine Fin.lastCases ?_ ?_
    · simpa only [pack, Fin.snoc_last, abs_zero] using size_nonneg l
    · simpa [pack] using abs_apply_le_size l
  · apply size_vector_le_iff.mpr
    intro i
    simpa [pack] using abs_apply_le_size (pack l 0) i.castSucc

omit [GenericTheory] in
theorem pack_sub (l l' : Launch K) (s t : K) :
    pack l s - pack l' t = pack (l-l') (s-t) := by
  funext j
  induction j using Fin.lastCases with
  | last => rfl
  | cast i => simp [pack]

omit [GenericTheory] in
theorem pack_smul (l : Launch K) (s t : K) : t • pack l s = pack (t • l) (t*s) := by
  funext j
  induction j using Fin.lastCases with
  | last => rfl
  | cast i => simp [pack]

end Launch

namespace Park

omit [GenericTheory] in
theorem start_sub (l l') : p.start i l - p.start i l' = pack (l-l') 0 := by
  rw [start, start, Launch.pack_sub, sub_self]

omit [GenericTheory] in
theorem start_step (l v) (c : K) :
    p.start i (l + c • v) - p.start i l = c • pack v 0 := by
  rw [start_sub, add_sub_cancel_left, Launch.pack_smul, mul_zero]

theorem start_size (l l') : size (p.start i l - p.start i l') = size (l-l') := by
  rw [start_sub, Launch.pack_size]

end Park

namespace Ride
variable {r : Ride p i}
variable {l l' : Launch K}

theorem Sails.coin (s : r.Sails) (hl : p.Label l) (hl' : p.Label l') :
    r.Coin r 0 (size (l-l')) l l' :=
  ⟨s.alike.mono (size_nonneg _), hl, hl', by rw [add_zero, Park.start_size]⟩

variable [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]

namespace Sails
variable (s : r.Sails)
include s

section
variable (hl : p.Label l) {t} (ht : p.Time t)
include hl ht

theorem compare (hl' : p.Label l') :
    size (r.f.pos (l, t) - r.f.pos (l', t) - pack (l-l') 0) ≤ p.ε 609 * size (l-l') := by
  simpa only [add_zero, Park.start_sub] using (s.coin hl hl').pos ht

theorem compare_shift (hl' : p.Label l') (hd : l 2 = l' 2) :
    size (r.f.pos (l, t) - r.f.pos (l', t) - pack (l-l') 0) ≤ p.ε 643 * size (l-l') := by
  have h := (coin_slide s hl hl' hd).pos ht
  rw [add_sub_cancel, sub_self, sub_zero, ← sub_sub, Park.start_sub, Launch.pack_size] at h
  kv p [h]

end

variable {a} (ha : p.Box a) (v : Launch K)
include ha

omit [GenericTheory] [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory] in
theorem at_box : r.f.Cruising a := s.cruises ha.label ha.time

theorem jac :
    size (difZ r.f.pos a (v, 0) - pack v 0) ≤ p.ε 609 * size v := by
  obtain ⟨l, t⟩ := a
  apply Bounds.tangent ((s.at_box ha).hol_pos.hasDifZ _)
  filter_upwards [ha.label.line v] with x hx
  rw [Launch.pack_smul, mul_zero]
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_left_comm]
  simpa only [add_sub_cancel_left, size_smul] using s.compare hx ha.time ha.label

theorem jac_shift (hv : v 2 = 0) :
    size (difZ r.f.pos a (v, 0) - pack v 0) ≤ p.ε 643 * size v := by
  obtain ⟨l, t⟩ := a
  apply Bounds.tangent ((s.at_box ha).hol_pos.hasDifZ _)
  filter_upwards [ha.label.line v] with x hx
  rw [Launch.pack_smul, mul_zero]
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_left_comm]
  simpa only [add_sub_cancel_left, size_smul] using
    s.compare_shift hx ha.time ha.label (by simp [hv])

theorem jac_mom :
    size (difZ r.f.mom a (v, 0)) ≤ 403*p.H * size v := by
  obtain ⟨l, t⟩ := a
  apply Bounds.tangent_size ((s.at_box ha).hol_mom.hasDifZ _)
  filter_upwards [ha.label.line v] with x hx
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_left_comm]
  simpa only [add_sub_cancel_left, size_smul] using
    (s.coin hx ha.label).mom_size ha.time

end Sails
end Ride

/-- The first three components. -/
@[expose] def nip : K4 →ₗ[K] Launch K where
  toFun x k := x k.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Nip
omit [Request] [Design] [Block]

theorem size_le (x) : size (nip x) ≤ size x :=
  size_vector_le_iff.mpr fun k => abs_apply_le_size x k.castSucc

omit [GenericTheory]

theorem pack_nip (x) : pack (nip x) (x 3) = x := by
  funext j
  fin_cases j <;> rfl

theorem pack (v : Launch K) (t : K) : nip (pack v t) = v :=
  by funext k; fin_cases k <;> rfl

theorem ender : nip ender = 0 := by
  funext k
  fin_cases k <;> rfl

theorem single (x : K) : nip (Pi.single 2 x) = Pi.single 2 x := by
  funext k
  fin_cases k <;> rfl

end Nip

namespace Ride
variable {r : Ride p i} [D.Geo.MeridianTheory]

/-- Exact restricted momentum at launch. -/
theorem SetUp.nip (h : r.SetUp) (l : Launch K) :
    nip (r.f.notch l).key = nip r.h + Pi.single 2 (p.H * l 2) := by
  rw [Notch.key, map_add, map_smul, Nip.ender, smul_zero, add_zero, h.hint, map_add, Nip.single]

variable [ArcTheory] [IntegrationTheory]

namespace Sails
variable (s : r.Sails)
include s

theorem compare_nip {l l'} (hl : p.Label l) (hl' : p.Label l') {t} (ht : p.Time t) :
    size (nip (r.f.mom (l, t)) - nip (r.f.mom (l', t)) - Pi.single 2 (p.H * (l 2-l' 2))) ≤
      p.ε 609 * size (l-l') := by
  have h := (Nip.size_le _).trans ((s.coin hl hl').mom ht)
  rw [map_sub, map_sub, map_sub, s.setup.nip, s.setup.nip, add_sub_add_left_eq_sub,
    ← Pi.single_sub, ← mul_sub] at h
  exact h

theorem jac_nip {a} (ha : p.Box a) (v : Launch K) :
    size (nip (difZ r.f.mom a (v, 0)) - Pi.single 2 (p.H * v 2)) ≤ p.ε 609 * size v := by
  obtain ⟨l, t⟩ := a
  apply Bounds.tangent (((s.at_box ha).hol_mom.hasDifZ _).linear nip)
  filter_upwards [ha.label.line v] with x hx
  rw [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, mul_left_comm]
  rw [← Pi.single_smul, smul_eq_mul, mul_left_comm x]
  simpa only [Pi.add_apply, add_sub_cancel_left, size_smul, Pi.smul_apply, smul_eq_mul] using
    s.compare_nip hx ha.label ha.time

end Sails

end Ride

/-! ## Yaw

The ratio (second component of momentum / first component) in
pocket coordinates. This not only separates the slots: it will even
separate a slot from a slightly repitched copy of itself. For that
comparison, a mere additive-error approximation is inadequate. We
compare shots arrived at a common point.
-/

namespace Ride

/-- Yaw ratio in pocket coordinates. -/
@[expose] def ratio (r : Ride p i) (a : Coord K) := r.f.mom a 1 / r.f.mom a 0

variable [ArcTheory] [IntegrationTheory] [D.Geo.MeridianTheory]
variable {r : Ride p i}

namespace Sails
variable (s : r.Sails) {a} (ha : p.Box a)
include s ha

theorem lead : |r.f.mom a 0 - 1| ≤ p.ε 609 := by
  rw [← s.setup.target.leading]
  exact size_vector_le_iff.mp (s.mom_close ha.label ha.time) 0

theorem lead_pos : 0 < r.f.mom a 0 := by ks p [s.lead ha]

omit [D.Geo.MeridianTheory] in
theorem axial : |r.f.mom a 1 - r.h 1| ≤ p.ε 609 :=
  size_vector_le_iff.mp (s.mom_close ha.label ha.time) 1

theorem ratio_eq : r.f.mom a 1 = r.ratio a * r.f.mom a 0 :=
  (div_mul_cancel₀ _ (s.lead_pos ha).ne').symm

theorem yaw : |r.ratio a - (2*i.band.bar + 2) * p.yaw| ≤ 0.01 * p.yaw := by
  have e : |r.h 1 - r.pitch| ≤ 0.004 * p.yaw := by
    rw [s.setup.solution.2]
    ksolve [s.setup.pitch, s.setup.mild.scale]
  have h : |r.ratio a - r.pitch| ≤ 0.005 * p.yaw := by
    ks p [e, s.axial ha, s.lead ha, s.ratio_eq ha, s.setup.pitch]
  change |r.ratio a - ((2*i.band.bar + 2) * p.yaw + r.t)| ≤ _ at h
  ks p [h, s.increment]

theorem ratio_bounds : 0.99 * p.yaw ≤ r.ratio a ∧ r.ratio a ≤ 3.01 * p.yaw := by
  have h : |(i.band.bar : K)| ≤ 0.5 := by cases i.band <;> norm_num [Band.bar]
  ks p [s.yaw ha, h]

end Sails

/-- A meeting. -/
structure Meeting {j} (r : Ride p i) (r' : Ride p j) (S : K4) (E : K) (a b : Coord K) :
    Prop extends r.Alike r' S E where
  box : p.Box a
  box' : p.Box b
  meet : r.f.pos a = r'.f.pos b + S

namespace Meeting
variable {S : K4} {E : K} {a b : Coord K}

section
variable {j : Seat} {r' : Ride p j} (m : r.Meeting r' S E a b)
include m

theorem start : size (p.start i a.1 - (p.start j b.1 + S)) ≤ 5 * (p.ε 609 * E) := by
  simpa only [span, m.meet, sub_self, size_zero, zero_add] using
    (m.span_estimate m.box m.box').depth

theorem time : |a.2-b.2| ≤ 3 * (p.ε 609 * E) := by
  simpa only [span, m.meet, sub_self, size_zero, zero_add] using
    (m.span_estimate m.box m.box').time

theorem coin : r.Coin r' S E a.1 b.1 :=
  ⟨m.toAlike, m.box.label, m.box'.label, m.start.trans (by ks p [m.nonneg])⟩

theorem arrival :
    size (r.f.mom a - r'.f.mom b - ((r.f.notch a.1).key - (r'.f.notch b.1).key)) ≤
      p.ε 608 * E := by
  have h := m.coin.mom m.box'.time
  have t := m.left.mom_step m.box.label m.box.time m.box'.time
  rw [Prod.mk.eta] at h t
  rw [← sub_add_sub_cancel _ (r.f.mom (a.1, b.2)) (r'.f.mom b), add_sub_assoc]
  apply (size_add_le ..).trans
  ks p [h, t, m.time, m.nonneg]

theorem lead : |r.f.mom a 0 - r'.f.mom b 0| ≤ p.ε 608 * E := by
  have h := (Nip.size_le _).trans m.arrival
  rw [map_sub, map_sub, map_sub, m.left.setup.nip, m.right.setup.nip] at h
  have e := size_vector_le_iff.mp h 0
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    add_zero] at e
  change |_ - (r.h 0 - r'.h 0)| ≤ _ at e
  rw [m.left.setup.target.leading, m.right.setup.target.leading, sub_self, sub_zero] at e
  exact e

theorem axial :
    |r.f.mom a 1 - r'.f.mom b 1 - (r.h 1 - r'.h 1)| ≤ p.ε 608 * E := by
  have h := (Nip.size_le _).trans m.arrival
  rw [map_sub, map_sub, map_sub, m.left.setup.nip, m.right.setup.nip] at h
  have e := size_vector_le_iff.mp h 1
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    add_zero] at e
  exact e

/-- Comparing yaw even for a very fine shift of aim. -/
theorem ratio_gap :
    |r.h 1 - r'.h 1| ≤ 1.01 * |r.ratio a - r'.ratio b| + 2 * p.ε 608 * E := by
  have u : |r.f.mom a 0| ≤ 1.01 := by ks p [m.left.lead m.box]
  have v : |r'.ratio b| ≤ 1 := by ks p [m.right.ratio_bounds m.box']
  have t : |r.f.mom a 1 - r'.f.mom b 1| ≤
      1.01 * |r.ratio a - r'.ratio b| + p.ε 608 * E := by
    rw [m.left.ratio_eq m.box, m.right.ratio_eq m.box']
    rw [← sub_add_sub_cancel _ (r'.ratio b * r.f.mom a 0), ← sub_mul, ← mul_sub]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_mul]
    ksolve [m.lead, u, v]
  ksolve [t, m.axial]

end

/-- In particular, separation for the same seat with changed pitch. -/
theorem separation {r' : Ride p i} (m : r.Meeting r' S E a b)
    (he : E ≤ 10 * |r.t-r'.t|) :
    0.9 * |r.t-r'.t| ≤ |r.ratio a - r'.ratio b| := by
  have e := m.ratio_gap
  rw [m.left.setup.solution.2, m.right.setup.solution.2, ← sub_mul,
    show r.pitch - r'.pitch = r.t - r'.t by unfold Ride.pitch Stone.pitch; ring] at e
  ks p [he, e, m.left.setup.mild.scale]

end Meeting

end Ride

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
