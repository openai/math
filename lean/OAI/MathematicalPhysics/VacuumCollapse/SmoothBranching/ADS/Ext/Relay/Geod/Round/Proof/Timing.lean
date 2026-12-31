module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Compare

/-!
# Time derivatives and variations
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-!
## Time derivatives

Promote agreement with the trial by using the flow equations as
germ identities at the endpoint.
-/

section

def drift [Zoom] (s : K) (g : Background K) (a : Data) :=
  endpoint g a - plane s g a

def driftX [Zoom] (s : K) (g : Background K) (a : Data) :=
  (drift s g a).1

def posEnd [Zoom] (g : Background K) (a : Data) := (endpoint g a).1

def driftRate [Zoom] (s : K) (g : Background K) (a : Data) :=
  ham g (endpoint g a) - jetTangent s g a.1 a.2

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

namespace Trip

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

variable (p : Trip m s E g z t)
include p

theorem drift_smooth : Fell (SmoothZ (drift s g) (path z t)) :=
  (p.actual.field.and p.charts).mono fun e => e.1.sub e.2.plane_smooth

theorem drift_hol : Fell (HolAt (drift s g) (z, t)) :=
  p.drift_smooth.mono fun e => hol_here e (end_mem (z, t))

theorem tick_germ :
    Local (z, t) (fun a => HasDifZ (drift s g) a (0, 1) (driftRate s g a)) := by
  have h : Local (z, t) (fun a : Data => HasDifZ (endpoint g) a (0, 1) (ham g (endpoint g a))) :=
    p.safe.mono fun k =>
      (safe_near (b := (z, t)) k.choose_spec).mono fun a q => by
        dsimp only
        rw [← safe_tick q (b := a)]
        exact q.ode.1.hasDifZ _
  have f : Fell (HolAt (fun a : Data => a.2) (z, t)) := .of_forall HolAt.id.snd
  have n : -t ≲ᶜ 1 := by cost [p.time]
  hereof [h, ex_germ f p.time, ex_germ (f.mono fun q => q.neg) n]
  intro _ a h k l
  refine h.sub ((plane_tangent s g a.1 k l).congr_line (.of_forall fun v => ?_))
  simp [plane]

end Trip

/-- A trip plus licenses for certain launch directions. -/
structure Tour (m s E : HK) (g : [Drop] → Background K)
    (w : Spot (Phase K)) (t : HK) : Prop extends Trip m s E g w.x t where
  card : License w s g

/-- Agreement with trial in position, through n time derivatives
and selected launch directions, **before** scaling the coordinates. -/
abbrev Accuracy (s : HK) (g : [Drop] → Background K)
    (w : Spot (Phase K)) (t : HK) (n : ℕ) (r : HK) :=
  Lock (watch w t n) (T w.x.1) s g (fun a => a.1) (fun a => a.2) r

/-- Agreement in phase, also covering the cost of metric error at
actual position. Same watch as `Accuracy`. -/
abbrev Match (m s E : HK) (g : [Drop] → Background K)
    (w : Spot (Phase K)) (t : HK) (n : ℕ) (r : HK) :=
  Trails (watch w t n) (T w.x.1) m s E g g (fun a => a.1) (fun a => a.2) (endpoint g) r

variable {w : Spot (Phase K)} {r b : HK} {n : ℕ}

namespace Tour

variable (p : Tour m s E g w t)
include p

variable [GenericTheory] [ArcTheory]

theorem synch (h : Tiny (watch w t n) r (drift s g))
    (k : Paid (watch w t n) m s E g (posEnd g) r) :
    Match m s E g w t n r :=
  ⟨p.card.watchPilot _ _, clock_tame p.time _, k, h⟩

variable [ElemTheory]

theorem flex (h : Tiny (watch w t n) r (drift s g)) (c : r ≲ᶜ 1) :
    Flex (watch w t n) 1 (posEnd g) := by
  have j := (p.card.watchPilot t n).tame (clock_tame p.time n)
  have a := ((h.mono c).add j).flex
  simp only [drift, plane, sub_add_sub_cancel, Flex, sub_sub_sub_cancel_right] at a
  exact a.fst

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem accuracy (h : Tiny (watch w t n) r (driftX s g)) (a : s^2 ≲ᶜ r) (c : r ≲ᶜ 1) :
    Accuracy s g w t n r :=
  ⟨p.card.watchPilot _ _, p.card.heading.watch_fst _ _, p.ne, clock_tame p.time _,
    p.there.band, a, c, h⟩

/-- One more time derivative for free in position error. -/
theorem from_match (h : Match m s E g w t n r) :
    Accuracy s g w t (n + 1) r := by
  refine p.accuracy (tiny_plus.mpr ⟨h.diff.fst, h.velocity.diff.congr ?_⟩) h.paid.lo h.paid.hi
  hereof [p.tick_germ]
  intro _ a k
  exact k.fst.difZ.symm

/-- ...or in phase, paying gradient. -/
theorem step (h : Match m s E g w t n r)
    (k : Fee (watch w t n) s g (posEnd g) b) (le : r ≲ᶜ b) :
    Tiny (watch w t (n + 1)) b (drift s g) := by
  refine tiny_plus.mpr ⟨h.diff.mono le, (h.residual k le).congr ?_⟩
  hereof [p.tick_germ]
  intro _ a k
  exact k.difZ.symm

theorem match_polar (high : Fell (0.09 ≤ |(sail g w.x t).1 3|))
    (h : Tiny (watch w t n) (s^2) (drift s g))
    (i : (watch w t n).dirs.length ≤ 2) :
    Match m s E g w t n (s^2) :=
  p.synch h ((p.flex h (by cost [p.sm])).paid_polar p.there i high)

theorem step_polar (high : Fell (0.09 ≤ |(sail g w.x t).1 3|))
    (h : Match m s E g w t n (s^2))
    (i : (watch w t n).dirs.length ≤ 1) :
    Match m s E g w t (n + 1) (s^2) :=
  p.match_polar high
    (p.step h (h.paid.flex.fee_polar p.there i high) (.refl _)) (Nat.succ_le_succ i)

end Tour

abbrev staticSpot (z : [Drop] → Phase K) := Spot.atPt z

section

local notation "w₀" => staticSpot z

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem tour [GenericTheory] [ArcTheory] [ElemTheory] : Tour m s E g w₀ t :=
  ⟨p, p.license⟩

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem match0 : Match m s E g w₀ t 0 (m^1998) :=
  have h : Tiny (watch w₀ t 0) (m^1998) (drift s g) := tiny_pt.mpr ⟨p.drift_hol, p.phase⟩
  p.tour.synch h ((p.tour.flex h (by cost [p.small])).paid0 p.there rfl)

theorem match1 : Match m s E g w₀ t 1 (m^998) := by
  have k : Fee (watch w₀ t 0) s g (posEnd g) (mist m (sail g z t).1) :=
    p.match0.paid.flex.fee0 p.there rfl
  have h := (p.tour.step p.match0 k (by cost [p.pos])).mono p.there.mist_small
  have c : m^998 ≲ᶜ 1 := by cost [p.small]
  exact p.tour.synch h (((p.tour.flex h c).paid1 p.there le_rfl).mono p.there.mist_small c)

theorem match_clear (a : Fell (clear s (sail g z t).1)) :
    Match m s E g w₀ t 1 (s * E) :=
  have h := p.tour.step p.match0 (p.match0.paid.flex.fee_clear p.there rfl a)
    (by cost [p.s0, p.e0])
  p.tour.synch h ((p.tour.flex h (by cost [p.s0, p.e0])).paid_clear p.there le_rfl a)

end Trip

namespace HighTrip

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]
    (p : HighTrip m s E g z t)
include p

theorem match0P : Match m s E g w₀ t 0 (s^2) :=
  p.tour.match_polar p.high (tiny_pt.mpr ⟨p.drift_hol, p.sharp⟩) (Nat.zero_le _)

theorem match1P : Match m s E g w₀ t 1 (s^2) :=
  p.tour.step_polar p.high p.match0P (Nat.zero_le _)

theorem match2P : Match m s E g w₀ t 2 (s^2) :=
  p.tour.step_polar p.high p.match1P le_rfl

end HighTrip

end

/-! ### Leading-order picture in ordinary coordinates

Including the derivative estimates later needed to estimate the
screen axes and cross terms.
-/

local notation "F[" a "]" => flight s g (Prod.fst a) (Prod.snd a)
local notation "P[" a "]" => endpoint g a

structure Still (s : HK) (g : [Drop] → Background K) (i : Spot Data) (r : HK) : Prop where
  sm : r ≺ᶜ 1
  pays : s ≲ᶜ r
  band : Fell ((endpoint g i.x).1 ∈ band)
  basis : Local i.x (fun a => Duo (flight s g a.1 a.2).d (flight s g a.1 a.2).u)
  rad : Like i r (fun a => srad (endpoint g a).1) (fun _ => 3)
  dir : Like i r (fun a => sdir (endpoint g a).1) (fun a => (flight s g a.1 a.2).d)
  v : Like i r (fun a => vel g (endpoint g a))
    (fun a => ktx (K.sqrt 27) ((3 : K) • (flight s g a.1 a.2).u))
  p : Like i r (fun a => (endpoint g a).2)
    (fun a => ktx (9 / K.sqrt 27) ((-3 : K) • (flight s g a.1 a.2).u))

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem still (h : Match m s E g w t n r) (pay : s ≲ᶜ b) (c : r ≲ᶜ b) (sm : b ≺ᶜ 1) :
    Still s g (watch w t n) b := by
  have a := h.pilot.atPlane h.clock
  have f := h.pilot.flyer h.clock
  refine ⟨sm, pay, h.view.here, ?_, ?_, ?_, (h.velocity.mono c).trans (f.vel₁.mono pay),
    (h.momentum.mono c).trans (f.p_like.mono pay)⟩
  · hereof [a]
    exact fun _ k => k.duo
  · refine Like.trans ?_ ((f.r₁.constant f.small.bound).mono pay)
    refine (h.view.rad.mono c).congr (.of_forall fun _ => rfl) ?_
    hereof [a]
    exact fun _ k => k.rad
  · refine (h.view.dir.mono c).congr (.of_forall fun _ => rfl) ?_
    hereof [a]
    exact fun _ k => k.dir

namespace Still
open scoped KSize

variable {i : Spot Data} (h : Still s g i r)
include h

omit [ElemTheory] in
theorem dr4 : Like i r (fun a => dr P[a].1) (fun a => ktx 0 F[a].d) :=
  .tx .zero h.dir

omit [ElemTheory] in
theorem pace_like : Like i r (fun a => pace g P[a]) (fun _ => 1) :=
  h.v.time.congrRight fun _ => by rw [T, ktx_zero, div_self sqrt27_ne]

omit [ElemTheory] in
theorem rel_like : Like i r (fun a => rel s P[a].1 (vel g P[a])) (fun a => F[a].u) := by
  have sm := h.pays.trans h.sm.bound
  have S := ((Split.self (w := i) sm).constant sm).mono h.pays
  have R := h.rad.inv (band_rad h.band) (by cost [])
  refine ((R.smul (h.v.sp.sub ((h.dr4.dot h.v).smul h.dir))).sub
    ((S.third.mul h.pace_like).smul h.dir.axial3)).congr (.of_forall fun _ => rfl) ?_
  hereof [h.basis]
  intro _ a k
  rw [dot_space, ktx_zero, ksp_ktx, ksp_ktx, dotProduct_smul, k.de]
  rw [zero_mul, smul_zero, add_zero, zero_smul, sub_zero, zero_div, zero_mul, zero_smul, sub_zero]
  exact inv_smul_smul₀ (by norm_num) _

theorem speed_like : Like i r (fun a => speed s g P[a]) (fun _ => 1) := by
  have x : Like i r (fun a =>
      rel s P[a].1 (vel g P[a]) ⬝ᵥ rel s P[a].1 (vel g P[a])) (fun _ => 1) := by
    refine (h.rel_like.dot h.rel_like).congr (.of_forall fun _ => rfl) ?_
    hereof [h.basis]
    exact fun _ k => k.ee
  exact (x.sqrt (by cost [x.diff.val, h.sm]) (by cost []) (by cost [x.diff.val, h.sm])
    (by cost [])).congrRight fun _ => K.sqrt_one

theorem star_like : Like i r (fun a => star s g P[a]) (fun a => F[a].u) :=
  ((h.speed_like.inv (by cost [h.speed_like.diff.val, h.sm]) (by cost [])).smul
    h.rel_like).congrRight fun _ => by rw [inv_one, one_smul]

omit [GenericTheory] [ArcTheory] [ElemTheory] in
theorem basis_at : Fell (Duo F[i.x].d F[i.x].u) := h.basis.self

theorem show_kin :
    Fell (let z := P[i.x]
          0.99 ≤ speed s g z ∧ pace g z ∈ Icc 0.99 1.01 ∧ |srad z.1 - 3| ≤ 0.001) := by
  simp only [mem_Icc]
  cost! [h.speed_like.diff.val, h.pace_like.diff.val, h.rad.diff.val, h.sm]

omit [ArcTheory] [ElemTheory] in
theorem show_sizes : Fell (size P[i.x].2 ≤ 10 ∧ size (vel g P[i.x]) ≤ 10) := by
  have unit := h.basis_at.mono fun q => size_unit q.ee
  have v : Fell (size (ktx (K.sqrt 27) ((3 : K) • F[i.x].u)) ≤ 6) := by
    rainof [unit]; intro _ k; exact (size_tx ..).trans (by ksize [k])
  have p : Fell (size (ktx (9 / K.sqrt 27) ((-3 : K) • F[i.x].u)) ≤ 6) := by
    rainof [unit]; intro _ k
    have lo : (5 : K) ≤ K.sqrt 27 := by ksize []
    exact (size_tx ..).trans (by ksize [k, lo])
  rw [fell_and]
  constructor
  · cost! +size [p, h.p.diff.bound, h.sm]
  · cost! +size [v, h.v.diff.bound, h.sm]

end Still

end

section
open scoped ZoomCalc.KGrow

variable [Zoom]

theorem disc_band [GenericTheory] {x : K4} (h : |srad x - 3| ≤ 0.001)
    {w} (k : 0 ≤ w) :
    disc w x ⊆ band := by
  intro y hy
  have m := (Cart.high_size.mpr hy).mono k
  have n : size (y - x) ≤ 0.001 := by kgrow [m]
  exact (abs_sub_le _ (srad x) _).trans (by linarith only [radius_lip y x, h, n])

variable {A R : Type} [KClose A] [Arcs A] [Reps A R] {D : Set A}

theorem smooth_time {x : A → K4} (h : SmoothZ x D) :
    SmoothZ (fun y => T (x y)) D :=
  smooth_divc (h.apply 0) _

theorem smooth_ph {x : A → K4} (s : K) (h : SmoothZ x D) :
    SmoothZ (fun y => φ s (x y)) D :=
  (SmoothZ.const _).mul (smooth_time h)

theorem smooth_cross {d e : A → KV 3} (p : SmoothZ d D) (q : SmoothZ e D) :
    SmoothZ (fun y => cross (d y) (e y)) D := by
  unfold cross
  apply smooth_vec3
  all_goals exact ((p.apply _).mul (q.apply _)).sub ((p.apply _).mul (q.apply _))

variable [KModel A] [GenericTheory] [ArcTheory] [ElemTheory]

omit [ArcTheory] in
theorem smooth_len {u : A → KV 3} (p : SmoothZ u D) (k : CompactZ D)
    (n : ∀ x ∈ D, len (u x) ≠ 0) :
    SmoothZ (fun x => len (u x)) D :=
  (smooth_dot p p).sqrt k fun x hx => by rw [← len_sq]; exact pow_ne_zero _ (n x hx)

theorem smooth_radial {x : A → K4} (p : SmoothZ x D) (k : CompactZ D)
    (h : ∀ y ∈ D, srad (x y) ≠ 0) :
    SmoothZ (fun y => srad (x y)) D ∧ SmoothZ (fun y => sdir (x y)) D :=
  have r := smooth_len (smooth_sp p) k h
  ⟨r, (r.inv k h).smul (smooth_sp p)⟩

theorem smooth_n {x : A → K4} (s : K) (p : SmoothZ x D) (k : CompactZ D)
    (h : ∀ y ∈ D, srad (x y) ≠ 0) :
    SmoothZ (fun y => n s (x y)) D := by
  simp only [n_write]
  exact smooth_turn (smooth_ph s p).neg (smooth_radial p k h).2 k

structure Orbitals (s : K) (g : Background K) (a : A → Phase K) (D : Set A) : Prop where
  vel_s : SmoothZ (fun y => vel g (a y)) D
  R_s : SmoothZ (fun y => srad (a y).1) D
  d_s : SmoothZ (fun y => sdir (a y).1) D
  V_s : SmoothZ (fun y => V s g (a y)) D
  W_s : SmoothZ (fun y => W s g (a y)) D
  star_s : SmoothZ (fun y => star s g (a y)) D
  front_s : SmoothZ (fun y => front s g (a y)) D

omit [GenericTheory] [ArcTheory] [ElemTheory] in
theorem band_ne {x : K4} (h : x ∈ band) : srad x ≠ 0 := by
  change |srad x - 3| ≤ 0.01 at h; linarith only [(abs_le.mp h).1]

theorem Medium.orbitals {s : K} {g : Background K} {a : A → Phase K}
    (p : Medium g) (q : SmoothZ a D) (k : CompactZ D)
    (b : ∀ y ∈ D, (a y).1 ∈ band)
    (u : ∀ y ∈ D, speed s g (a y) ≠ 0) :
    Orbitals s g a D := by
  have v : SmoothZ (fun y => vel g (a y)) D :=
    (smooth_mv (smooth_inv (p.smooth.comp q.fst k (fun _ => b _)) k
      (fun _ hy => p.det _ (b _ hy))) q.snd).neg
  have n := fun y hy => band_ne (b y hy)
  obtain ⟨r, d⟩ := smooth_radial q.fst k n
  have e := smooth_dot (smooth_tx (.const (0 : K)) d) v
  have t : SmoothZ (fun y => rel s (a y).1 (vel g (a y))) D :=
    ((r.inv k n).smul ((smooth_sp v).sub (e.smul d))).sub ((smooth_ph s v).smul (smooth_axial d))
  have st := ((smooth_len t k u).inv k u).smul t
  have ph := (smooth_ph s q.fst).neg
  refine ⟨v, r, d, smooth_divc e _, ?_, st, ?_⟩
  · simp only [W, dn_write]
    exact smooth_turn ph t k
  · simp only [front_write]
    exact smooth_turn ph st k

theorem frame_of {s : K} {g : Background K} {z : Phase K}
    (p : Medium g) (b : z.1 ∈ band) (sym : (g z.1).IsSymm)
    (k : 0.99 ≤ speed s g z ∧ pace g z ∈ Icc 0.99 1.01 ∧ |srad z.1 - 3| ≤ 0.001)
    (sz : size z.2 ≤ 10 ∧ size (vel g z) ≤ 10)
    (e : energy g z = 0) :
    Frame s g z := by
  have u : speed s g z ≠ 0 := by linarith only [k.1]
  have a := p.orbitals (s := s) .id' (.singleton z) (by simpa) (by simpa)
  have r := band_ne b
  have d : Duo (n s z.1) (front s g z) := by
    rw [n_write, front_write]
    exact (duo_star r u).rot _
  exact ⟨hol_here p.smooth b, p.det _ b, sym,
    hol_here (smooth_n s .id' (.singleton z.1) (by simpa)) rfl,
    funext (fun v => (Calc.angular s (.id (v := v)) r).difZ),
    e, by rw [speed_write]; exact k.1,
    k.2.1, k.2.2, sz, ⟨hol_here a.vel_s rfl, hol_here a.V_s rfl, hol_here a.W_s rfl,
      hol_here a.front_s rfl⟩, d.de, d.dd, d.ee⟩

end

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

section

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem HighTrip.still_polar (p : HighTrip m s E g z t) :
    Still s g (watch (staticSpot z) t 1) s :=
  still p.match1P (.refl _) (by cost [p.sm]) p.sm

namespace Trip
open scoped ZoomCalc.KRing

variable (p : Trip m s E g z t)
include p

theorem still1 : Still s g (watch (staticSpot z) t 1) (m^998) :=
  still p.match1 (by cost [p.s0]) (.refl _) (by cost [p.small])

theorem conservation : Fell (Action g z t) := by
  have k : Fell (∀ u ∈ U, |srad (track g z t u).1 - 3| ≤ 0.001) := by
    drip u hu
    exact (p.part hu).still1.show_kin.mono fun h => h.2.2
  rainof [k, p.safe, p.profile]
  rintro _ a ⟨_, h⟩ r
  exact h.action fun _ hu _ hx => r.symm _ (disc_band (a _ hu) h.nonneg hx)

theorem null : Fell (energy g (sail g z t) = 0) :=
  (p.conservation.and p.seed).mono fun a => a.1.energy_eq.trans a.2.null

theorem frame : Fell (Frame s g (sail g z t)) := by
  rainof [p.medium, p.there.band, p.there.symm, p.still1.show_kin, p.still1.show_sizes, p.null]
  exact frame_of

/-- The pace formula in terms of coordinate radii. -/
theorem pace_cost :
    pace g (sail g z t) - (srad z.1 / srad (sail g z t).1)^2 ≲ᶜ m^1998 := by
  let x : HK := srad z.1
  let y : HK := srad (sail g z t).1
  let a : HK := R s z.1
  let b : HK := (flight s g z t).R
  let c : HK := 2 / 3 * (a - b)
  let P : HK := pace g (sail g z t)
  have u : Fell (x = 3 + s * a) :=
    p.ne.mono fun h => by unfold a R x; rw [mul_div_cancel₀ _ h, add_sub_cancel]
  have r : y - (3 + s * b) ≲ᶜ m^1998 := by
    have h : y - srad (jetPlane s g z t).1 ≲ᶜ m^1998 := p.match0.view.rad.diff.val
    have k : Fell (y - srad (jetPlane s g z t).1 = y - (3 + s * b)) :=
      p.plane_at.mono fun e => congrArg (fun x => y - x) e.rad
    cost [h, k]
  have v : P - (1 + s * c) ≲ᶜ m^1998 := by
    have h := p.match0.velocity.time.diff.val
    simp only [jetTangent, Flight.vel4, vec_time] at h
    exact h
  have aa : a ≲ᶜ 1 := p.rad
  have bb : b ≲ᶜ 1 := p.flyer.R.val
  have cc : c ≲ᶜ 1 := by unfold c; cost [aa, bb]
  let j : HK := y - 3
  have jj : j ≲ᶜ s := by
    have k : Fell (j = (y - (3 + s * b)) + s * b) := .of_forall (by intro; unfold j; ring)
    cost [p.s0, r, bb, k]
  have low : 1 ≲ᶜ y := p.there.shifted
  have ne : Fell (y ≠ 0) := p.there.rad_ne
  have e : Fell (P - (x / y)^2 =
      (P - (1 + s * c)) + (6 * (y - (3 + s * b)) + j^2 - (s * a)^2 + s * c * j * (6 + j)) / y^2) := by
    rainof [ne, u]
    intro _ n e; rw [e]; unfold j c; kring +merge [n]
  change P - (x / y)^2 ≲ᶜ m^1998
  cost [p.s0, v, e, r, jj, cc, aa, low]

end Trip

end

/-! ### Reporting the trajectory comparison -/

def pulse (t : HK) (n : ℕ) : Spot K := ⟨t, List.replicate n (fun [Drop] => 1)⟩

section

variable {B : [Drop] → Type}
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
  {n : ℕ} {r : HK}
  {f g : [Drop] → Data → B}

theorem Tiny.slice [ArcTheory] (h : Tiny (watch (staticSpot z) t n) r f) :
    Tiny (pulse t n) r (fun u => f (z, u)) := by
  refine Tiny.pull (φ := fun u => (z, u)) (φ' := fun u => (0, u))
    (f := f) (fun _ => .pair (.const _) .id) (fun _ _ => .pair (.const _) .id) ?_
  simpa only [watch, staticSpot, Spot.atPt, List.map_nil, List.append_nil,
    pulse, Spot.map, List.map_replicate] using h

theorem Like.slice [ArcTheory] (h : Like (watch (staticSpot z) t n) r f g) :
    Like (pulse t n) r (fun u => f (z, u)) (fun u => g (z, u)) :=
  ⟨h.fstT.slice, h.sndT.slice, h.diff.slice⟩

namespace Tiny

variable {F : [Drop] → K → B}

theorem lower (h : Tiny (pulse t (n + 1)) r F) : Tiny (pulse t n) r F :=
  h.down (w := pulse t n) (v := 1)

theorem tick (h : Tiny (pulse t (n + 1)) r F) :
    Tiny (pulse t n) r (fun u => difZ F u 1) :=
  h.dif (w := pulse t n) (v := 1)

variable {a : HK}

abbrev Covers (a r : HK) := r ≺ᶜ₀ a ∧ Fell (0 ≤ a)

theorem hit (h : Tiny (pulse t n) r F) (k : Covers a r) :
    Fell (size (F t) ≤ a) := by
  have b : size (F t) ≲ᶜ r := h.bound
  cost [b, k.1, k.2]

theorem pair_hit (h : Tiny (pulse t 1) r F) (k : Covers a r) :
    Fell (C1 F t a) :=
  (h.hit k).and (h.tick.hit k)

theorem dbl (h : Tiny (pulse t 2) r F) (k : Covers a r) :
    Fell (size (sec F t) ≤ a) :=
  h.tick.tick.hit k

theorem dbl_k [GenericTheory] {F : [Drop] → K → K} (h : Tiny (pulse t 2) r F) (k : Covers a r) :
    Fell (|sec F t| ≤ a) := by
  simpa only [Cart.size_k] using h.dbl k

end Tiny

end

theorem Like.sec_clock [GenericTheory] [ArcTheory] {F : [Drop] → K → K} {a r : HK}
    (h : Like (pulse t 2) r F (fun u => u)) (k : Tiny.Covers a r) :
    Fell (|sec F t| ≤ a) := by
  have g := h.dif (w := pulse t 1) (v := 1)
  have p := (g.dif (w := pulse t 0) (v := 1)).diff.hit k
  simpa only [sec, difZ_id, difZ_const, sub_zero, Cart.size_k] using p

section

variable [GenericTheory] [ArcTheory] [ElemTheory]
    {r : HK} {w : Spot (Phase K)} {n : ℕ}

theorem radius_tame (h : Accuracy s g w t n r) (k : r / s ≲ᶜ 1) :
    Tame (watch w t n) (fun a => R s (sail g a.1 a.2).1) :=
  ((h.rad_trial.mono k).add (h.pilot.trialR_like (h.clock.like r)).fstT).congr
    (.of_forall fun _ => sub_add_cancel _ _)

theorem Accuracy.elapsed (h : Accuracy s g w t n r) (k : r ≲ᶜ s) :
    Like (watch w t n) s (fun a => tau g a.1 a.2) (fun a => a.2) :=
  h.tau_err k (.refl _)

end

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem Trip.reading (p : Trip m s E g z t) {c : HK} (q : Plenty c) :
    Fell (Reading c m s E g z t) := by
  have one := p.tour.from_match p.match0
  have two := p.tour.from_match p.match1
  have high (k : Fell (polarRun g z t)) : HighTrip m s E g z t := ⟨p, k⟩
  have hot k := p.tour.from_match (high k).match1P
  have cr : Tiny.Covers (c * s) (s^2 / s) := by unfold Tiny.Covers; cost [p.s0, q.info]
  rainmk
  · exact p.frame
  · exact p.actual.hol
  · exact (one.elapsed (by cost [p.s0])).diff.slice.pair_hit (by
      unfold Tiny.Covers; cost [p.s0, q.info])
  · cost [p.pace_cost, p.m0]
  · exact one.r_error.slice.pair_hit (by unfold Tiny.Covers; cost [p.s0])
  · exact one.n_error.slice.pair_hit (by unfold Tiny.Covers; cost [p.m0])
  · exact (two.tau_err (.refl _) (by cost [p.s0])).slice.sec_clock
      (by unfold Tiny.Covers; cost [p.m0])
  · exact two.n_error.slice.dbl (by unfold Tiny.Covers; cost [p.m0])
  · exact two.r_error.slice.dbl_k (by unfold Tiny.Covers; cost [p.s0])
  · drip k
    exact (p.tour.from_match (p.match_clear k)).r_error.slice.dbl_k
      (by unfold Tiny.Covers; cost [p.s0, p.e0, q.info])
  · drip k
    have a := p.tour.from_match (high k).match2P
    have d : Tiny.Covers c 1 := by unfold Tiny.Covers; cost [q.info]
    exact ((radius_tame a (by cost [p.s0])).slice.tick.dbl_k d).and (a.angle.fstT.slice.tick.dbl d)
  · drip k
    have a := (hot k).r_error.slice
    have b := (hot k).n_error.slice
    have d := ((hot k).elapsed (by cost [p.sm])).slice
    have cn : Tiny.Covers (c * s^2) (s^2) := by unfold Tiny.Covers; cost [p.s0, q.info]
    have cs : Tiny.Covers (c * s) s := by unfold Tiny.Covers; cost [p.s0, q.info]
    simp only [fell_and]
    exact ⟨a.lower.pair_hit cr, b.lower.pair_hit cn, d.sec_clock cs, a.dbl_k cr, b.dbl cn⟩
  · drip k
    exact ((hot k).fixed_r.slice.lower.pair_hit cr).and ((hot k).fixed_n.slice.lower.pair_hit cr)
  · drip k
    exact ((hot k).fixed_r.slice.dbl_k cr).and ((hot k).fixed_n.slice.dbl cr)

end

/-!
## First variation

Apply the model comparison through the first variation jet.
For accuracy in angular position even at an equatorial landing,
use the shorter-path estimate with an endpoint-distance weight.
-/

section

variable [Zoom]

abbrev span (t : K) := uIcc 0 t

theorem span_eq (t : K) : span t = (fun u => t * u) '' U := by
  refine Set.Subset.antisymm ?_ (image_subset_iff.mpr (fun _ hu => part t hu))
  intro x hx
  change x ∈ uIcc 0 t at hx
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [uIcc_of_ge h.le] at hx
    exact ⟨x / t, ⟨div_nonneg_of_nonpos hx.2 h.le, (div_le_iff_of_neg h).mpr (by simpa using hx.1)⟩,
      mul_div_cancel₀ x h.ne⟩
  · simp at hx; exact ⟨0, start, by simp [hx]⟩
  · rw [uIcc_of_le h.le] at hx
    exact ⟨x / t, ⟨div_nonneg hx.1 h.le, (div_le_iff₀ h).mpr (by simpa using hx.2)⟩,
      mul_div_cancel₀ x h.ne'⟩

theorem compact_span [GenericTheory] (t : K) : CompactZ (span t) :=
  KModel.compactZ_Icc ..

theorem path_span (z : Phase K) (t : K) :
    MapsTo (fun u => (z, u)) (span t) (path z t) := by
  rw [span_eq]
  rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩

end

section

variable [Zoom] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module ℝ B] [Reps A B] [RepsCart A B]
    [ArcTheory]

theorem Leg.prefix {y : K → A} {t : K} (p : Leg y (span t)) : Leg (fun u => y (t * u)) U := by
  have h : LiftsOn (fun u => t * u) U := (LiftsOn.const _).mul .id
  have m : MapsTo (fun u => t * u) U (span t) := fun _ => part _
  refine ⟨fun _ hu => (p.hol _ (m hu)).comp ((HolAt.const _).mul .id),
    p.lifts.comp h m, ?_⟩
  exact ((LiftsOn.const _).smul (p.lifts_dif.comp h m)).congr fun u hu =>
    (dt_prefix ((p.hol _ (m hu)).hasDifZ _)).difZ.symm

end

/-- Error of variation in phase. -/
def fluct [Zoom] (s : K) (g : Background K) (z u : Phase K) (t : K) : Phase K :=
  difZ (drift s g) (z, t) (u, 0)

def fluctX [Zoom] (s : K) (g : Background K) (z u : Phase K) (t : K) :=
  (fluct s g z u t).1

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {r : HK}

section

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]
    {A RA : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup RA] [∀ [Drop], Module ℝ RA]
    [∀ [Drop], Reps A RA] [∀ [Drop], RepsCart A RA]
    {y : [Drop] → K → A}

omit [ElemTheory] [TransferTheory] [FilterTheory] in
theorem thru_span (h : Fell (Leg y (span t))) (init : size (y 0) ≲ᶜ r)
    {L F : [Drop] → K → K} (l : Bill 1 L) (q : Bill r F)
    (k : ∀ u : HK, Moment u →
      t * size (difZ y (t * u) 1) ≲ᶜ L u * size (y (t * u)) + F u) :
    size (y t) ≲ᶜ r := by
  suffices size (y (t * 1)) ≲ᶜ r by simpa only [mul_one]
  refine through_U (y := fun u => y (t * u)) (h.mono fun a => a.prefix)
    (by simpa only [mul_zero]) l q ?_
  intro u hu
  refine cost_eq ?_ ((h.and hu.fell).mono fun a =>
    (dt_prefix ((a.1.hol _ (part _ a.2)).hasDifZ _)).difZ.symm)
  simpa only [Cart.size_smul] using (show |t| * size (difZ y (t * u) 1) ≲ᶜ _ from by cost [k u hu])

/-- Trip Gronwall principle, allowing even a levy factor on the feedback
cost. Useful also in the screen comparison. -/
theorem Trip.grow (p : Trip m s E g z t)
    (h : Fell (Leg y (span t))) (init : size (y 0) ≲ᶜ r)
    (k : ∀ u : HK, Moment u →
      size (difZ y (t * u) 1) ≲ᶜ (size (y (t * u)) + |r|) * levy m s g z (t * u) 1) :
    size (y t) ≲ᶜ r :=
  thru_span h init p.bill
    ((p.bill.scale (b := |r|) (by cost [])).mono (by cost []))
    fun u hu => by cost +size [k u hu, (p.part hu).levy_act p.time]

end

variable {u : [Drop] → Phase K}

local notation "F" => fluct s g z u
local notation "X" => fluctX s g z u

section

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem fluct_smooth : Fell (SmoothZ F (span t)) :=
  p.drift_smooth.mono fun h =>
    (smooth_dif h (u, 0)).comp (.pair (.const _) .id') (compact_span _) (path_span z t)

theorem fluct_rate :
    Fell (difZ F t 1 = difZ (driftRate s g) (z, t) (u, 0)) := by
  rainof [p.drift_hol, p.tick_germ]
  intro _ h k
  rw [show difZ F t 1 = _ from dif_right (fun a => difZ (drift s g) a (u, 0)) z t, h.difZ_comm]
  exact difZ_congr (k.mono fun _ q => q.difZ) _

theorem fluctX_smooth : Fell (SmoothZ X (span t)) :=
  p.fluct_smooth.mono fun h => h.fst

theorem fluctX_rate :
    Fell (difZ X t 1 = difZ (fun a => (driftRate s g a).1) (z, t) (u, 0)) := by
  rainof [p.drift_hol, p.tick_germ, p.fluct_smooth (u := u), p.fluct_rate (u := u)]
  intro _ h k m a
  have q : HolAt (driftRate s g) (z, t) :=
    (h.holAt_difZ_const _).congr (k.mono fun _ x => x.difZ)
  unfold fluctX
  rw [q.difZ_fst, (hol_here m right_mem_uIcc).difZ_fst, a]

theorem fluct_once (a : size (drift s g (z, t)) ≲ᶜ r) (b : size (F t) ≲ᶜ r) :
    Tiny (watch (once z u) t 0) r (drift s g) :=
  (tiny_pt.mpr ⟨p.drift_hol, a⟩).once b

theorem flex_flow (k : size u ≲ᶜ r) :
    Flex (watch (once z u) t 0) r (endpoint g) :=
  Flex.once_pt p.actual.hol ((p.actual.sensitivity _).trans (by cost +size [k]))

end Trip

theorem fluct_tame (p : Trip m s E g z t) (a : License (once z u) s g)
    (h : size u ≲ᶜ 1) :
    size (F t) ≲ᶜ 1 := by
  have b := (p.flex_flow h).delta
  have c := ((a.watchPilot t 0).tame (clock_tame p.time 0)).flex.delta
  have q : Flex (watch (once z u) t 0) 1 (drift s g) := by
    refine (b.sub c).congr (.of_forall fun _ => ?_)
    rw [sub_sub_sub_cancel_right, sub_sub_sub_comm]; rfl
  exact (q.dif (w := .atPt (z, t)) (u := (u, 0))).bound

theorem Match.fx (p : Trip m s E g z t) (h : Match m s E g (once z u) t 0 r) :
    size (difZ X t 1) ≲ᶜ r :=
  cost_eq (h.velocity.diff.dif (w := .atPt (z, t)) (v := (u, 0))).bound
    (p.fluctX_rate.mono Eq.symm)

theorem Match.ff {b : HK} (p : Trip m s E g z t)
    (h : Match m s E g (once z u) t 0 r)
    (fee : Fee (watch (once z u) t 0) s g (posEnd g) b)
    (k : r ≲ᶜ b) :
    size (difZ F t 1) ≲ᶜ b :=
  cost_eq ((h.residual fee k).dif (w := .atPt (z, t)) (v := (u, 0))).bound
    (p.fluct_rate.mono Eq.symm)

end

theorem Launch.fluct_zero [GenericTheory] [ArcTheory] [ElemTheory]
    (p : Launch (once z u) (T z.1) m s E g (fun a => a) r) :
    size (F 0) ≲ᶜ r := by
  refine cost_eq (p.origin.dif (v := u) (w := .atPt z)).bound (.of_forall ?_)
  intro _
  change difZ (fun y => y - jetPlane s g y 0) z u = difZ (drift s g) (z, 0) (u, 0)
  rw [← difZ_line, ← difZ_line (f := drift s g)]
  simp [drift, plane, endpoint]

/-! ### Polar case -/

namespace HighTrip

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]
  (p : HighTrip m s E g z t) (q : Wiggle m s E g z u)
include p q

omit [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory] in
theorem plan : Tour m s E g (once z u) t :=
  ⟨p.toTrip, (q.launch_polar p.start_high).license⟩

theorem sync (k : size (F t) ≲ᶜ r) (lo : s^2 ≲ᶜ r) (hi : r ≲ᶜ 1) :
    Match m s E g (once z u) t 0 r :=
  let paid := (p.flex_flow q.size1).fst.paid_polar p.there (Nat.le_succ _) p.high
  (p.plan q).synch (p.fluct_once (p.sharp.trans lo) k) (paid.mono lo hi)

theorem feedback :
    size (difZ F t 1) ≲ᶜ size (F t) + s^2 := by
  have lo : s^2 ≲ᶜ size (F t) + s^2 := by cost +size []
  have h := p.sync q (by cost +size []) lo
    (by cost [p.sm, fluct_tame p.toTrip (p.plan q).card q.size1])
  exact h.ff p.toTrip ((h.paid.flex.fee_polar p.there le_rfl p.high).mono lo) (.refl _)

theorem fluct_bound : size (F t) ≲ᶜ s^2 :=
  p.grow (p.fluct_smooth.mono fun h => leg_of h) (q.launch_polar p.start_high).fluct_zero fun _ hv => by
    cost +size [(p.subtrip hv).feedback q, (p.part hv).levy_one]

theorem accuracy2 : Accuracy s g (once z u) t 2 (s^2) :=
  have h := p.sync q (p.fluct_bound q) (.refl _) (by cost [p.sm])
  (p.plan q).from_match ((p.plan q).step_polar p.high h le_rfl)

end HighTrip

/-! ### Small variations -/

structure Ripple (m s E : HK) (g : [Drop] → Background K)
    (z u : [Drop] → Phase K) (t : HK) : Prop
    extends Trip m s E g z t where
  wiggle : Wiggle m s E g z u
  tiny : size u ≲ᶜ m^9

namespace Ripple

variable (p : Ripple m s E g z u t)
include p

theorem subtrip {v : HK} (h : Moment v) : Ripple m s E g z u (t * v) :=
  ⟨p.part h, p.wiggle, p.tiny⟩

theorem plan [GenericTheory] [ArcTheory] [ElemTheory] : Tour m s E g (once z u) t :=
  ⟨p.toTrip, (p.wiggle.launch_small p.tiny).license⟩

-- Rate of error in position (resp. phase) can be charged to Fx
-- (resp. Ff), a sum of linear feedback and small sources. For
-- example the Hessian spike in momentum variation gets multiplied
-- by position variation, which costs only m^9 by coarse sensitivity.

local notation "Ms" => mist m (Prod.fst (sail g z t))
local notation "Hl" => hail m (Prod.fst (sail g z t))
local notation "Fx" => size (F t) + m^1998 + m^9 * Ms
local notation "Ff" => size (F t) + Ms + m^9 * Hl

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem sync (k : size (F t) ≲ᶜ r) (a : m^1998 ≲ᶜ r) (b : m^9 * Ms ≲ᶜ r) (c : r ≲ᶜ 1) :
    Match m s E g (once z u) t 0 r :=
  p.plan.synch (p.fluct_once (p.phase.trans a) k)
    ((p.flex_flow p.tiny).fst.paid_d p.there le_rfl
      (by cost [p.pos]) (by cost [p.small]) a b c)

theorem synced : Match m s E g (once z u) t 0 (Fx) := by
  have k := fluct_tame p.toTrip p.plan.card p.wiggle.size1
  apply p.sync
  all_goals cost +size [p.m0, k, p.there.mist_small]

theorem rate_x : size (difZ X t 1) ≲ᶜ Fx := p.synced.fx p.toTrip

theorem rate : size (difZ F t 1) ≲ᶜ Ff := by
  refine p.synced.ff p.toTrip ?_ (by cost +size [p.m0])
  refine (p.flex_flow p.tiny).fst.fee_d p.there le_rfl
    (by cost [p.pos]) (by cost [p.small]) ?_ ?_
  · change Ms ≲ᶜ _; cost +size [p.pos]
  · change m^9 * Hl ≲ᶜ _; cost +size [p.pos]

theorem bill_rate :
    size (difZ F t 1) ≲ᶜ (size (F t) + |m^1006|) * levy m s g z t 1 := by
  cost +size [p.rate, p.levy_one, p.m0, p.levy_mist p.actual_gap, p.levy_hail p.actual_gap]

theorem fluct_bound : size (F t) ≲ᶜ m^1006 :=
  p.grow (p.fluct_smooth.mono fun h => leg_of h)
    ((p.wiggle.launch_small p.tiny).fluct_zero.trans (by cost [p.small]))
    fun _ hv => (p.subtrip hv).bill_rate

theorem accuracy1 : Accuracy s g (once z u) t 1 (m^1006) :=
  p.plan.from_match (p.sync p.fluct_bound (by cost [p.small])
    (by cost [p.m0, p.there.mist_small]) (by cost [p.small]))

/-- Rate bound at a point when `a` is at most order of distance
from the equator (including the m^1001 regularizer). -/
theorem weighted_rate {a : HK} (h : a ≲ᶜ cup m (sail g z t).1) (ha : Fell (0 < a)) :
    size (difZ F t 1) ≲ᶜ (size (F t) + |m^1998 / a|) * levy m s g z t 1 := by
  cost +size [p.rate, p.levy_one, p.m0, p.levy_mist p.actual_gap, h, ha, p.there.cup_bound]

end Ripple

/-! ### Landing weight -/

structure Arrival (m s E : HK) (g : [Drop] → Background K)
    (z u : [Drop] → Phase K) (t : HK) : Prop extends Ripple m s E g z u t where
  landed : Fell (land m g z t)

namespace Arrival

variable (p : Arrival m s E g z u t) {v : HK}
include p

local notation "tail[" v "]" => m^1001 + |t - t * v|

theorem tail_info (hv : Moment v) :
    Fell (0 < tail[v]) ∧ tail[v] ≲ᶜ 1 := by
  cost [hv.info, p.m0, p.time]

theorem away (hv : Moment v) {s' : HK} (h : Fell (s' ∈ span (t * v))) :
    tail[v] ≲ᶜ cup m (sail g z s').1 := by
  have a : Fell (|t - t * v| ≤ 1000 * cup m (sail g z s').1) := by
    rainof [p.landed, h, hv.fell]
    intro _ k h hv
    have b := part t hv
    refine le_trans ?_ (k.2 _ (uIcc_subset_uIcc left_mem_uIcc b h))
    rcases mem_uIcc.mp b with e|e
    · rw [span, uIcc_of_le e.1, mem_Icc] at h
      exact (abs_of_nonneg (sub_nonneg.mpr e.2)).le.trans
        ((sub_le_sub_left h.2 t).trans (le_abs_self _))
    · rw [span, uIcc_of_ge e.2, mem_Icc] at h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr e.1), abs_sub_comm]
      exact (by linarith only [h.1] : _ ≤ s' - t).trans (le_abs_self _)
  cost [a, p.pos]

theorem init [GenericTheory] [ArcTheory] [ElemTheory] : size (F 0) ≲ᶜ m^1998 :=
  (p.wiggle.launch_polar (by cost! [p.landed.mono fun h => h.1])).fluct_zero.trans
    (by cost [p.s0])

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem weighted_phase (hv : Moment v) :
    size (F (t * v)) ≲ᶜ m^1998 / (tail[v]) := by
  have q := p.subtrip hv
  obtain ⟨a, b⟩ := p.tail_info hv
  refine q.grow (q.fluct_smooth.mono fun h => leg_of h) (by cost [p.init, a, b]) ?_
  intro w hw
  exact (q.subtrip hw).weighted_rate (p.away hv (hw.fell.mono (part _))) a

theorem rate_pos (hv : Moment v) :
    size (difZ X (t * v) 1) ≲ᶜ m^1998 / (tail[v]) := by
  cost [(p.subtrip hv).rate_x, p.weighted_phase hv, p.m0, p.tail_info hv,
    p.away hv (s' := t * v) (.of_forall right_mem_uIcc)]

theorem pos_end :
    size (X t) ≲ᶜ m^1997 := by
  have init : size (X 0) ≲ᶜ m^1997 := by
    unfold fluctX
    cost +size [p.init, p.small]
  have k := (landing p.pos p.small p.time).scale (b := m^1998) (by cost [])
  refine thru_span (p.fluctX_smooth.mono fun h => leg_of h) init Bill.one (k.mono (by cost [])) ?_
  intro v hv
  cost +size [p.rate_pos hv, p.tail_info hv]

theorem accuracy0 : Accuracy s g (once z u) t 0 (m^1997) := by
  refine p.plan.accuracy ?_ (by cost [p.s0]) (by cost [p.small])
  refine (p.match0.diff.fst.mono (by cost [p.small])).once
    (cost_eq p.pos_end (p.drift_hol.mono fun k => (k.difZ_fst _).symm))

end Arrival

/-! ### Extracting the response -/

variable {n : ℕ} {D : HK} {w : [Drop] → Phase K}

section

variable [ArcTheory]
variable {B : [Drop] → Type}
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]
    {f : [Drop] → Data → B}

namespace Tiny

theorem varied (h : Tiny (watch (Proof.once z u) t n) r f) :
    Tiny (watch (staticSpot z) t n) r (fun a => difZ f a (u, 0)) := by
  induction n generalizing f with
  | zero => exact h.dif (w := .atPt (z, t)) (v := (u, 0))
  | succ n ih =>
    rw [watch_step] at h ⊢
    refine tiny_plus.mpr ⟨ih h.down, (ih h.dif).congr ?_⟩
    hereof [h.down.germ]
    exact fun _ q => q.difZ_comm _ _

theorem varied_mul [GenericTheory] (h : Tiny (watch (Proof.once z u) t n) r f)
    (k : Fell (D • u = w)) :
    Tiny (watch (staticSpot z) t n) (D * r) (fun a => difZ f a (w, 0)) := by
  refine (h.varied.times D).congr ?_
  hereof [h.germ, Local.of_fell k]
  intro _ a q e
  rw [← q.difZ_dir_smul, Prod.smul_mk, e, smul_zero]

theorem window {b : [Drop] → Data → B}
    (h : Tiny (watch (staticSpot z) t n) r (fun a => difZ b a (w, 0))) :
    Tiny (pulse t n) r (var (fun z t => b (z, t)) z w) := by
  refine h.slice.congr (.of_forall fun y => ?_)
  rw [var, ← difZ_line, ← difZ_line (f := fun x => b (x, y))]
  simp

theorem slot [GenericTheory] (h : Tiny (watch (Proof.once z u) t n) r f)
    (k : Fell (D • u = w)) :
    Tiny (pulse t n) (D * r) (var (fun z t => f (z, t)) z w) :=
  (h.varied_mul k).window

end Tiny

theorem Like.var_clock [GenericTheory] {a : [Drop] → Data → K}
    (h : Like (watch (once z u) t n) r a (fun y => y.2))
    (k : Fell (D • u = w)) :
    Tiny (pulse t n) (D * r) (var (fun z t => a (z, t)) z w) := by
  apply Tiny.window
  refine (h.diff.varied_mul k).congr ?_
  hereof [h.fstT.germ]
  intro _ y q
  rw [q.difZ_sub HolAt.id.snd]
  rw [(HasDifZ.id.snd).difZ, sub_zero]

end

structure Motion (m s E : HK) (g : [Drop] → Background K) (z w : [Drop] → Phase K)
    (D t : HK) : Prop extends Trip m s E g z t where
  varies : Fell (Varies s g z w D)

namespace Motion

variable (p : Motion m s E g z w D t)
include p

theorem nn : Fell (0 ≤ D) :=
  p.varies.mono fun k => (abs_nonneg _).trans k.rad

local notation "dil" => D⁻¹ • w

omit p in
theorem cancel [GenericTheory] (h : size w ≲ᶜ D) : Fell (D • dil = w) := by
  by_cases e : Fell (D = 0)
  · have b : Fell (size w = 0) := by cost [h, e]
    exact b.mono fun k => by rw [Cart.size_eq_zero.mp k, smul_zero, smul_zero]
  · have b : Fell (D ≠ 0) := by cost [e]
    exact b.mono fun k => smul_inv_smul₀ k _

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem wig (h : size w ≲ᶜ D) :
    Wiggle m s E g z dil := by
  refine ⟨p.toSpring, ?_, by simp only [Cart.size_smul]; cost [h]⟩
  rainof [p.reg, p.varies, p.nn]
  intro _ b k n
  have q (x : K) (a : |x| ≤ D) : |D⁻¹ * x| ≤ 1 := by
    rcases n.eq_or_lt with e|pos
    · rw [← e]; simp
    · rw [← div_eq_inv_mul, abs_div, abs_of_pos pos]; exact div_le_one_of_le₀ a n
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [b.paceHol.difZ_dir_smul, k.pace, smul_zero]
  · rw [b.energyHol.difZ_dir_smul, k.null, smul_zero]
  · rw [Prod.smul_fst, dotProduct_smul, smul_eq_mul, mul_div_assoc]
    exact q _ k.rad
  · rw [(b.rateHol s).difZ_dir_smul]
    exact q _ k.vel

theorem tiny (h : Fell (size w ≤ m^9 * D)) :
    Ripple m s E g z dil t ∧ Fell (D • dil = w) := by
  have b : size w ≲ᶜ D := by cost +size [p.m0, h]
  exact ⟨⟨p.toTrip, p.wig b, by simp only [Cart.size_smul]; cost +size [p.m0, h]⟩,
    cancel b⟩

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem high (k : Fell (polarRun g z t)) (h : Fell (size w ≤ D)) :
    Accuracy s g (once z dil) t 2 (s^2) ∧ Fell (D • dil = w) :=
  have a : size w ≲ᶜ D := by cost +size [h]
  ⟨(HighTrip.accuracy2 ⟨p.toTrip, k⟩ (p.wig a)), cancel a⟩

theorem response {c : HK} (q : Plenty c) :
    Fell (Response c m s g z w D t) := by
  have cs : Tiny.Covers (c * s * D) (D * s) := by unfold Tiny.Covers; cost [p.s0, p.nn, q.info]
  have cr : Tiny.Covers (c * s * D) (D * (s^2 / s)) := by unfold Tiny.Covers; cost [p.s0, p.nn, q.info]
  have cn : Tiny.Covers (c * s^2 * D) (D * s^2) := by unfold Tiny.Covers; cost [p.s0, p.nn, q.info]
  rainmk
  · drip h
    obtain ⟨r, e⟩ := p.tiny h
    have a := r.accuracy1
    simp only [fell_and]
    exact ⟨((a.elapsed (by cost [p.s0])).var_clock e).pair_hit cs,
      (a.n_error.slot e).pair_hit (by unfold Tiny.Covers; cost [p.m0, p.nn]),
      (a.r_error.slot e).pair_hit (by unfold Tiny.Covers; cost [p.s0, p.nn])⟩
  · drip k h
    obtain ⟨r, e⟩ := p.tiny h
    exact ((Arrival.accuracy0 ⟨r, k⟩).n_error.slot e).hit
      (by unfold Tiny.Covers; cost [p.m0, p.nn])
  · drip k h
    obtain ⟨a, e⟩ := p.high k h
    have b := (a.elapsed (by cost [p.sm])).var_clock e
    have r := a.r_error.slot e
    have d := a.n_error.slot e
    simp only [fell_and]
    exact ⟨b.lower.pair_hit cs, d.lower.pair_hit cn, r.lower.pair_hit cr,
      b.dbl_k cs, d.dbl cn, r.dbl_k cr⟩
  · drip k h
    obtain ⟨a, e⟩ := p.high k h
    exact ((a.fixed_r.slot e).lower.pair_hit cr).and ((a.fixed_n.slot e).lower.pair_hit cr)

end Motion

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
