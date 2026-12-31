module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

/-!
# Smooth fields and bills through trajectories

For the round calculation we need liftability of various time
paths and their jets. Here is uniform smooth structure through a
whole path, derived rather directly from TravelAPI.

We also use it to do Gronwall estimates with implicit constants
and integrable profiles, in particular the equatorial spike.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ZoomCalc.ZDiff

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

section

variable [Zoom]

section

variable [TransferTheory] [FilterTheory] [ArcTheory]
  {A RA : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup RA] [Module ℝ RA] [Reps A RA] [RepsCart A RA]
  {B RB : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup RB] [Module ℝ RB] [Reps B RB] [RepsCart B RB]
  {f : A → B} {s : Set A}

theorem smooth_dif (h : SmoothZ f s) (v : A) :
    SmoothZ (fun x => difZ f x v) s := by
  obtain ⟨r, h⟩ := h
  refine ⟨r, ⟨?_, ?_⟩⟩
  · refine (h.lifts.difZ_local (r := r) ?_).comp (f := fun x => (x, v))
      (.pair .id (.const v)) fun _ hx => ⟨hx, trivial⟩
    intro a ha
    refine ⟨?_, h.thick.hol a ha⟩
    intro b hb
    obtain ⟨x, hx, k⟩ := ha
    exact ⟨x, hx, kBall_trans hb k⟩
  · intro x hx
    exact (h.hol x hx).hol_difZ_const ⟨r, fun _ ha _ hb => kBall_trans hb ha⟩ v

theorem smooth_iter (h : SmoothZ f s) {n} (v : Fin n → A) :
    SmoothZ (fun x => iterZ n f x v) s := by
  induction n generalizing f with
  | zero => simpa only [iterZ_zero]
  | succ n ih =>
    simp only [iterZ_succ']
    exact ih (smooth_dif h _) _

end

section

variable {g : Background K} {z : Phase K} {s : K} {w : Scale} {h : ℝ}

theorem safe_weaken {k} (p : Safe h w g z s) (hk : h ≤ k) : Safe k w g z s where
  nonneg := p.nonneg.trans hk
  pays := ⟨p.pays.price_x.mono (neg_le_neg hk), p.pays.price_p.mono (neg_le_neg hk),
    p.pays.low_x.mono hk, p.pays.low_p.mono hk⟩
  reach := p.reach
  tank := let ⟨B, r, L, t, b, l⟩ := p.tank; ⟨B, r, L, t, b, l.mono hk⟩
  hol t ht := (p.hol t ht).mono (kBall_anti hk)

def path (z : Phase K) (s : K) : Set Data :=
  (fun t => (z, s * t)) '' Icc 0 1

theorem path_scale {a : Data} (ha : a ∈ path z s) {t} (ht : t ∈ Icc (0 : K) 1) :
    (a.1, a.2 * t) ∈ path z s := by
  obtain ⟨u, hu, rfl⟩ := ha
  exact ⟨u * t, ⟨mul_nonneg hu.1 ht.1, (mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩, by simp only [mul_assoc]⟩

theorem path_tube [GenericTheory] {r} (hr : 0 ≤ r * w.x) {a : Data} (ha : a ∈ path z s) :
    (endpoint g a).1 ∈ tube w r (track g z s) := by
  obtain ⟨u, hu, rfl⟩ := ha
  refine ⟨u, hu, ?_⟩
  simp only [endpoint, track, sub_self]
  rwa [Cart.size_zero]

theorem scale_disc {a b : Data} (hb : b ∈ disc h a) {t} (ht : t ∈ Icc (0 : K) 1) :
    (b.1, b.2 * t) ∈ disc h (a.1, a.2 * t) := by
  change High h (b - a) at hb
  change High h (b.1 - a.1, b.2 * t - a.2 * t)
  rw [← sub_mul]
  have t0 : Price 0 t := Price.of_le .one ht.1 ht.2
  exact hb.fst.pair (by simpa only [add_zero] using! hb.snd.mul_price t0)

variable [TravelAPI]

theorem path_safe (p : Safe h w g z s) {a : Data} (ha : a ∈ path z s) :
    Safe h w g a.1 a.2 := by
  obtain ⟨_, hu, rfl⟩ := ha
  exact p.subtime hu

variable [GenericTheory]

theorem smooth_path (p : Safe h w g z s) : SmoothZ (endpoint g) (path z s) := by
  obtain ⟨_, r, _, tank, _, _⟩ := p.tank
  obtain ⟨e, ⟨G, m⟩, _⟩ := tank.breathes
  let k := max h e
  have q := safe_weaken p (le_max_left h e)
  refine ⟨100 * k, ⟨?_, ?_⟩⟩
  · let T := k + 1
    let τ : Hy ℝ := rep (mon T)
    have kt : k < T := lt_add_one k
    have fine : Fine k τ := ⟨T, _, .rep _, .mon _, q.nonneg.trans_lt kt, kt.le⟩
    refine ⟨fun a => Raw.sail τ G a.1 a.2, ?_⟩
    rintro b ⟨a, ha, hb⟩ b' rb
    have near := ((path_safe q ha).perturb.2 b hb).1
    refine near.reads ?_ fine rb.fst rb.snd
    intro t ht
    refine m.mono ?_
    have atime := path_scale ha ht
    have ty := path_tube (g := g) (mul_nonneg tank.pos_r.le tank.pos_x.le) atime
    have dist := ((path_safe q atime).perturb.2 _ (scale_disc hb ht)).2.fst
    have near : (track g b.1 b.2 t).1 ∈ kBall k (endpoint g (a.1, a.2 * t)).1 := dist
    exact fun _ hy => ⟨_, ty, kBall_anti (le_max_right h e) (kBall_trans hy near)⟩
  · intro a ha
    simpa only [sub_add_cancel] using!
      (path_safe q ha).perturb.1.hol.add (.const ((sail g a.1 a.2).1, 0))

end

section

variable {A RA : Type} [Reps A RA] [Arcs A] [KClose A] {D : Set A}
    {n : ℕ} {u v : A → KV n} {f g h : A → K}

theorem smooth_dot (a : SmoothZ u D) (b : SmoothZ v D) :
    SmoothZ (fun x => u x ⬝ᵥ v x) D :=
  .sum fun i _ => (a.apply i).mul (b.apply i)

theorem smooth_divc (a : SmoothZ f D) (c : K) : SmoothZ (fun x => f x / c) D := by
  simp only [div_eq_mul_inv]
  exact a.mul (.const _)

theorem smooth_tx (a : SmoothZ f D) (b : SmoothZ u D) :
    SmoothZ (fun x => ktx (f x) (u x)) D := by
  refine .pi (Fin.cases ?_ (fun i => ?_))
  · simpa only [ktx, Fin.cons_zero]
  · simpa only [ktx, Fin.cons_succ] using b.apply i

theorem smooth_sp {v : A → KV (n + 1)} (b : SmoothZ v D) :
    SmoothZ (fun x => ksp (v x)) D :=
  .pi fun i => b.apply i.succ

theorem smooth_vec3 (a : SmoothZ f D) (b : SmoothZ g D) (c : SmoothZ h D) :
    SmoothZ (fun x => vec3 (f x) (g x) (h x)) D := by
  apply SmoothZ.pi
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c

variable {w : A → KV 3}

theorem smooth_axial (a : SmoothZ w D) : SmoothZ (fun x => axial (w x)) D :=
  smooth_vec3 (a.apply 1).neg (a.apply 0) (.const _)

theorem smooth_turn [KModel A] [GenericTheory] [ElemTheory]
    (a : SmoothZ f D) (b : SmoothZ w D) (k : CompactZ D) :
    SmoothZ (fun x => turn (f x) (w x)) D := by
  simp only [turn_write]
  have c := a.cos k
  have s := a.sin k
  exact smooth_vec3 ((c.mul (b.apply 0)).sub (s.mul (b.apply 1)))
    ((s.mul (b.apply 0)).add (c.mul (b.apply 1))) (b.apply 2)

end

theorem smooth_prefix (z : Phase K) (t : K) :
    SmoothZ (fun u => (z, t * u)) (Icc 0 1) :=
  .pair (.const _) ((SmoothZ.const _).mul .id')

theorem compact_path [GenericTheory] (z : Phase K) (t : K) : CompactZ (path z t) :=
  (KModel.compactZ_Icc 0 1).image (smooth_prefix z t).liftsOn

section

variable [ArcTheory] {z : Phase K}
    {B RB : Type}
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup RB] [Module ℝ RB] [Reps B RB] [RepsCart B RB]

theorem smooth_start {f : Phase K → B} (h : HolAt f z) (t : K) :
    SmoothZ (fun a : Data => f a.1) (path z t) := by
  have sf : SmoothZ f {z} := by
    obtain ⟨r, h⟩ := h
    refine ⟨r, ⟨h.lifts_disc.mono ?_, ?_⟩⟩
    · rintro _ ⟨_, rfl : _ = z, b⟩
      exact b
    · rintro _ (rfl : _ = z)
      exact h
  refine sf.pre_fst ?_
  rintro _ ⟨_, _, rfl⟩
  exact rfl

end

/-- Trial plane as an endpoint function. -/
def plane (s : K) (g : Background K) (a : Data) : Phase K :=
  jetPlane s g a.1 a.2

structure Charts (s : K) (g : Background K) (z : Phase K) (t : K) : Prop where
  plane_smooth : SmoothZ (plane s g) (path z t)
  d : SmoothZ (fun a => (flight s g a.1 a.2).d) (path z t)
  u : SmoothZ (fun a => (flight s g a.1 a.2).u) (path z t)
  k : SmoothZ (fun a => (flight s g a.1 a.2).k s) (path z t)

theorem charts_of [GenericTheory] [ArcTheory] [ElemTheory] {s : K} {g : Background K}
    {z : Phase K} {t : K}
    (hr : HolAt (fun a : Phase K => R s a.1) z)
    (hv : HolAt (V s g) z) (hp : HolAt (pitch s g) z)
    (hd : HolAt (fun a : Phase K => sdir a.1) z)
    (hu : HolAt (star s g) z)
    (he : ∀ a ∈ path z t, ExpOK a.2 ∧ ExpOK (-a.2)) :
    Charts s g z t := by
  have r := smooth_start hr t
  have v := smooth_start hv t
  have p := smooth_start hp t
  have d := smooth_start hd t
  have u := smooth_start hu t
  have k := compact_path z t
  have id : SmoothZ (fun a : Data => a) (path z t) := .id'
  have e := id.snd.exp k fun a h => (he a h).1
  have n := id.snd.neg.exp k fun a h => (he a h).2
  have C := smooth_divc (e.add n) 2
  have S := smooth_divc (e.sub n) 2
  have a := r.sub p
  let f := fun a : Data => flight s g a.1 a.2
  have rad : SmoothZ (fun y => (f y).R) (path z t) :=
    (p.add (a.mul C)).add (v.mul S)
  have b : SmoothZ (fun y => (f y).b) (path z t) :=
    (a.mul S).add (v.mul C)
  have κ : SmoothZ (fun y => (f y).κ) (path z t) :=
    (SmoothZ.const ((2 : K) / 3)).mul (r.sub rad)
  have time : SmoothZ (fun y => elapsed s g y.1 y.2) (path z t) :=
    id.snd.add ((SmoothZ.const (2 * s / 3)).mul ((a.mul id.snd).sub (b.sub v)))
  have rot := (SmoothZ.const (s / 3)).mul time
  have c := time.cos k
  have sin := time.sin k
  have D : SmoothZ (fun y => (f y).d) (path z t) :=
    smooth_turn rot ((c.smul d).add (sin.smul u)) k
  have U : SmoothZ (fun y => (f y).u) (path z t) :=
    smooth_turn rot ((sin.neg.smul d).add (c.smul u)) k
  have s' : SmoothZ (fun _ => s) (path z t) := .const _
  have r' : SmoothZ (fun y => (f y).radius s) (path z t) :=
    .add (.const 3) (s'.mul rad)
  refine ⟨?_, D, U, .add (.const 1) (s'.mul κ)⟩
  have X := (smooth_divc (id.fst.fst.apply 0) (K.sqrt 27)).add time
  have three : SmoothZ (fun _ => (3 : K)) (path z t) := .const _
  have nine : SmoothZ (fun _ => (9 : K)) (path z t) := .const _
  have pitch' := (smooth_dot (smooth_axial D) U).neg
  have t' := nine.add (s'.mul ((((SmoothZ.const (6 : K)).mul rad).add
    (nine.mul κ)).sub (three.mul pitch')))
  have v' := (((SmoothZ.const (-3 * s)).mul b).smul D).sub
    ((three.add (s'.mul (rad.add (three.mul κ)))).smul U)
  exact (smooth_tx ((SmoothZ.const (K.sqrt 27)).mul X) (r'.smul D)).pair
    (smooth_tx (smooth_divc t' (K.sqrt 27)) v')

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    [GenericTheory] [ArcTheory] [ElemTheory]

theorem Spring.charts {z : [Drop] → Phase K} (p : Spring m s E g z) {t : HK} (ht : t ≲ᶜ 1) :
    Fell (Charts s g z t) := by
  have e : Fell (∀ a ∈ path z t, ExpOK a.2 ∧ ExpOK (-a.2)) := by
    suffices k : Fell (∀ u ∈ Icc (0 : K) 1, ExpOK (t * u) ∧ ExpOK (-(t * u))) by
      rainof [k]
      rintro _ h _ ⟨u, hu, rfl⟩
      exact h u hu
    drip u hu
    change Fell (0 ≤ u ∧ u ≤ 1) at hu
    exact (exp_bound (by cost [ht, hu])).1.and (exp_bound (by cost [ht, hu])).1
  have l := p.launch.pilot
  rainof [l.rad.hol, l.rate.hol, l.pitchT.hol, l.dir.hol, l.heading.hol, e]
  exact charts_of

end

/-! ## Gronwall accounting -/

section

variable [Zoom]

/-- Our accounting interval. -/
abbrev U : Set K := Icc 0 1

def NonnegLift (L : K → K) := LiftsOn L U ∧ ∀ x ∈ U, 0 ≤ L x

theorem start : 0 ∈ U := ⟨le_rfl, zero_le_one⟩

theorem stop : 1 ∈ U := ⟨zero_le_one, le_rfl⟩

variable {a b : K}

theorem nestU (ha : a ∈ U) : uIcc 0 a ⊆ U :=
  uIcc_subset_Icc start ha

theorem boxU (ha : a ∈ U) : (boxZ 0 a).set ⊆ U := by
  rw [boxZ_set_k]; exact nestU ha

def tally (L : K → K) := integralZ (boxZ 0 1) L

variable {f g L : K → K}

theorem tally_add : tally (fun t => f t + g t) = tally f + tally g := integralZ_add ..

theorem tally_mul : tally (fun t => a * f t) = a * tally f := integralZ_smul ..

theorem tally_const : tally (fun _ => a) = a := by
  rw [tally, integralZ_const, boxZ_mass]
  simp

variable [GenericTheory] [IntegrationTheory]

theorem box_posU (ha : a ∈ U) : (boxZ 0 a).Pos :=
  boxZ_pos_of_le fun _ => ha.1

theorem box_monoU (ha : a ∈ U) (p : LiftsOn f U) (q : LiftsOn g U)
    (h : ∀ t ∈ U, f t ≤ g t) :
    integralZ (boxZ 0 a) f ≤ integralZ (boxZ 0 a) g := by
  have := box_posU ha
  exact integralZ_mono (p.mono (boxU ha)).integrableZ (q.mono (boxU ha)).integrableZ
    fun t ht => h t (boxU ha ht)

theorem NonnegLift.tally_nonneg (p : NonnegLift f) : 0 ≤ tally f := by
  simpa only [tally, integralZ_zero] using
    box_monoU stop (.const 0) p.1 p.2

theorem NonnegLift.part [SolveTheory] (p : NonnegLift f) (ha : a ∈ U) :
    |integralZ (boxZ 0 a) f| ≤ tally f := by
  rw [← abs_of_nonneg p.tally_nonneg]
  apply SolveAPI.Gronwall.abs_int_mono
  · rw [uIcc_of_le zero_le_one]; exact p.1
  · rw [uIcc_of_le zero_le_one]; exact p.2
  · rw [uIcc_of_le zero_le_one]; exact nestU ha

variable {A RA : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup RA] [Module ℝ RA] [Reps A RA] [RepsCart A RA] {y : K → A}

theorem size_boxU (ha : a ∈ U) (p : LiftsOn y U) (q : LiftsOn f U)
    (h : ∀ t ∈ U, size (y t) ≤ f t) :
    size (integralZ (boxZ 0 a) y) ≤ integralZ (boxZ 0 a) f := by
  have := box_posU ha
  exact (size_integralZ_le_integralZ_size (p.mono (boxU ha)).integrableZ).trans
    (box_monoU ha (p.post Cart.lifts_size) q h)

variable [ArcTheory] [TransferTheory] [FilterTheory]

structure Leg (y : K → A) (I : Set K) : Prop where
  hol : ∀ t ∈ I, HolAt y t
  lifts : LiftsOn y I
  lifts_dif : LiftsOn (fun t => difZ y t 1) I

omit [GenericTheory] [IntegrationTheory] in
theorem leg_of {I : Set K} (p : SmoothZ y I) : Leg y I :=
  ⟨fun _ ht => ⟨_, p.choose_spec.hol _ ht⟩, p.liftsOn, (smooth_dif p 1).liftsOn⟩

omit [GenericTheory] [TransferTheory] [FilterTheory] in
theorem Leg.sub_U (ha : a ∈ U) (p : Leg y U) :
    y a - y 0 = integralZ (boxZ 0 a) (fun t => difZ y t 1) :=
  (integralZ_eq_sub (p.lifts.mono (nestU ha))
    (p.lifts_dif.mono (nestU ha)) fun t ht =>
      (p.hol t (nestU ha (uIoo_subset_uIcc_self ht))).hasDifZ 1).symm

omit [GenericTheory] in
theorem sub_boxU (ha : a ∈ U) (p : SmoothZ y U) :
    y a - y 0 = integralZ (boxZ 0 a) (fun t => difZ y t 1) :=
  (leg_of p).sub_U ha

omit [TransferTheory] [FilterTheory] in
theorem grown [SolveTheory] (p : Leg y U) (q : NonnegLift L) (r : NonnegLift f)
    (h : ∀ t ∈ U, size (difZ y t 1) ≤ L t * size (y t) + f t)
    (e : ExpOK |tally L|) :
    size (y 1) ≤ (size (y 0) + tally f) * growthZ L 0 1 := by
  have l := p.lifts.post Cart.lifts_size
  refine gronwallZ (f := fun t => size (y t))
    ?_ (fun _ _ => Cart.size_nonneg _) ?_ ?_ e ?_
  · rw [uIcc_of_le zero_le_one]; exact l
  · rw [uIcc_of_le zero_le_one]; exact q.1
  · rw [uIcc_of_le zero_le_one]; exact q.2
  rw [uIcc_of_le zero_le_one]
  intro t ht
  have k := size_boxU ht p.lifts_dif ((q.1.mul l).add r.1) h
  rw [← p.sub_U ht, integralZ_add] at k
  have a := Cart.size_add_le (y t - y 0) (y 0)
  rw [sub_add_cancel] at a
  refine a.trans ((add_le_add_left (k.trans (add_le_add (le_abs_self _)
    ((le_abs_self _).trans (r.part ht)))) _).trans ?_)
  exact le_of_eq (by ac_rfl)

end

section

variable [Overcast]

theorem real_cost (c : ℝ) : K.real c ≲ᶜ 1 := by
  refine bound_one_iff.mpr ⟨|c| + 1, by positivity, Fell.of_forall ?_⟩
  intro _
  rw [abs_le, ← map_neg, K.real_strictMono.le_iff_le, K.real_strictMono.le_iff_le, ← abs_le]
  exact (lt_add_one _).le

/-- Taking a sufficiently large standard constant within a cloud. -/
theorem plenty_exists {p : [Drop] → K → Prop}
    (h : ∀ C : HK, Plenty C → Fell (p C)) :
    ∃ c : ℝ, 0 < c ∧ Fell (p (K.real c)) := by
  by_contra! g
  let bad : [Drop] → ℕ → Prop := fun n => ¬ p (K.real (n + 1))
  obtain ⟨k, inf, no⟩ := overspill (fun [u : UIdx] => @bad ⟨u⟩)
    (fun n => fell_iff_ev.mp (fell_not.mpr (g (n + 1) (by positivity))))
  let n : [Drop] → ℕ := fun [Drop] => @k Drop.val
  let c : HK := K.real (n + 1)
  suffices Plenty c from fell_not.mp (show Fell (bad n) from no) (h c this)
  constructor
  · intro l
    obtain ⟨r, _, l⟩ := bound_one_iff.mp l
    obtain ⟨m, hm⟩ := exists_nat_gt r
    have big : Fell (m ≤ n) := near_atTop.mp inf m
    obtain ⟨i, f, b⟩ := (l.and big).exists
    let := i
    have e := K.real_strictMono.le_iff_le.mp ((le_abs_self (K.real ((n : ℝ) + 1))).trans f)
    exact hm.not_ge ((Nat.cast_le.mpr b).trans ((lt_add_one _).le.trans e))
  · exact .of_forall ((map_zero K.real) ▸ K.real_strictMono (by positivity : (0 : ℝ) < n + 1))

def Moment (t : HK) : Prop := Fell (t ∈ U)

theorem Moment.fell {t : HK} (h : Moment t) : Fell (t ∈ U) := h

theorem Moment.info {t : HK} (h : Moment t) : Fell (0 ≤ t ∧ t ≤ 1) := h

theorem morning : Moment 0 := Fell.of_forall start

theorem evening : Moment 1 := Fell.of_forall stop

/-- An integrable payment with total cost O(r). -/
structure Bill (r : HK) (f : [Drop] → K → K) : Prop where
  ok : Fell (NonnegLift f)
  total : tally f ≲ᶜ r

namespace Bill

variable {a b c : HK} {f g : [Drop] → K → K}

theorem mono (h : Bill a f) (p : a ≲ᶜ b) : Bill b f :=
  ⟨h.ok, h.total.trans p⟩

theorem at_nn (h : Bill a f) (t : Moment b) : Fell (0 ≤ f b) := by
  rainof [h.ok, t.fell]
  intro _ p q; exact p.2 _ q

theorem const (h : Fell (0 ≤ a)) : Bill a (fun _ => a) := by
  constructor
  · rainof [h]
    exact fun k => ⟨.const _, fun _ _ => k⟩
  · simp_rw [tally_const]
    exact .refl _

theorem one : Bill 1 (fun _ => 1) := const (by cost [])

theorem add (h : Bill a f) (k : Bill a g) : Bill a (fun t => f t + g t) := by
  constructor
  · rainof [h.ok, k.ok]
    exact fun p q => ⟨p.1.add q.1, fun t ht => add_nonneg (p.2 t ht) (q.2 t ht)⟩
  · simp_rw [tally_add]
    cost [h.total, k.total]

theorem scale (h : Bill a f) (hb : Fell (0 ≤ b)) : Bill (b * a) (fun t => b * f t) := by
  constructor
  · rainof [h.ok, hb]
    exact fun p q => ⟨(.const _ : LiftsOn ..).mul p.1,
      fun t ht => mul_nonneg q (p.2 t ht)⟩
  · simp_rw [tally_mul]
    cost [h.total]

end Bill

theorem uniform_U {f g : [Drop] → K → K}
    (h : ∀ t : HK, Moment t → (f t ≲ᶜ g t) ∧ Fell (0 ≤ g t)) :
    ∃ c : HK, c ≲ᶜ 1 ∧ Fell (0 < c) ∧ Fell (∀ t ∈ U, f t ≤ c * g t) := by
  obtain ⟨c, cp, l⟩ := plenty_exists (p := fun c => ∀ t ∈ U, f t ≤ c * g t) (by
    intro C k
    drip t ht
    cost [k.info, h t ht])
  exact ⟨K.real c, real_cost c, .of_forall ((map_zero K.real) ▸ K.real_strictMono cp), l⟩

variable [GenericTheory] [IntegrationTheory]

theorem Bill.smaller {a : HK} {f g : [Drop] → K → K}
    (h : Bill a g) (k : Fell (NonnegLift f))
    (b : ∀ t : HK, Moment t → f t ≲ᶜ g t) :
    Bill a f := by
  obtain ⟨c, u, v, w⟩ := uniform_U fun t ht => ⟨b t ht, h.at_nn ht⟩
  have j := h.scale (b := c) (by cost [v])
  refine ⟨k, CBound.trans (.of_le ?_) (j.total.trans (by cost [u]))⟩
  rainof [k, j.ok, w]
  intro _ p q r
  rw [abs_of_nonneg p.tally_nonneg]
  exact (box_monoU stop p.1 q.1 r).trans (le_abs_self _)

variable [SolveTheory]

section

variable {A RA : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup RA] [∀ [Drop], Module ℝ RA]
    [∀ [Drop], Reps A RA] [∀ [Drop], RepsCart A RA]
    {y : [Drop] → K → A} {f L : [Drop] → K → K} {a b : HK}

theorem box_part (hb : Moment b) (p : Fell (LiftsOn y U))
    (q : Bill a f) (h : ∀ t : HK, Moment t → size (y t) ≲ᶜ f t) :
    size (integralZ (boxZ 0 b) y) ≲ᶜ a := by
  obtain ⟨c, u, v, w⟩ := uniform_U (f := fun t => size (y t)) (g := f)
    fun t ht => ⟨h t ht, q.at_nn ht⟩
  have j := q.scale (b := c) (by cost [v])
  refine CBound.trans (.of_le ?_) (j.total.trans (by cost [u]))
  rainof [hb.fell, p, j.ok, w]
  intro _ t py pj k
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  exact (size_boxU t py pj.1 k).trans
    ((le_abs_self _).trans ((pj.part t).trans (le_abs_self _)))

variable [ArcTheory]

/-- Endpoint estimate for a vector-valued path by two lifted "bills".
Implicit constants in the derivative bound need not be supplied: we
use that it holds at every cloud moment. Apply to shorter prefixes as well
(by shortening the target time before rescaling it to the unit interval). -/
theorem through_U (p : Fell (Leg y U)) (z : size (y 0) ≲ᶜ a)
    (l : Bill 1 L) (q : Bill a f)
    (h : ∀ t : HK, Moment t → size (difZ y t 1) ≲ᶜ L t * size (y t) + f t) :
    size (y 1) ≲ᶜ a := by
  obtain ⟨c, u, v, w⟩ := uniform_U (f := fun t => size (difZ y t 1))
    (g := fun t => L t * size (y t) + f t) fun t ht =>
      ⟨h t ht, by cost +size [l.at_nn ht, q.at_nn ht]⟩
  have n : Fell (0 ≤ c) := by cost [v]
  have m := l.scale n
  have k := q.scale n
  obtain ⟨e, E⟩ := exp_bound (z := |tally (fun t => c * L t)|)
    (by cost [u, m.total])
  refine CBound.trans (y := (size (y 0) + tally (fun t => c * f t)) *
    K.exp |tally (fun t => c * L t)|) (.of_le ?_) (by cost [E, z, k.total, u])
  rainof [p, m.ok, k.ok, w, e]
  intro _ s lm kf r b
  rw [abs_of_nonneg (Cart.size_nonneg _)]
  refine (grown s lm kf ?_ b).trans (le_abs_self _)
  simpa only [mul_add, ← mul_assoc] using r

end

variable [ArcTheory] [TransferTheory] [FilterTheory]

omit [SolveTheory] in
theorem primitive_U {f y : [Drop] → K → K} {a : HK}
    (p : Fell (SmoothZ y U)) (z : y 0 ≲ᶜ a) (d : y 1 ≲ᶜ a)
    (q : Fell (NonnegLift f))
    (h : ∀ t : HK, Moment t → f t ≲ᶜ difZ y t 1 ∧ Fell (0 ≤ difZ y t 1)) :
    Bill a f := by
  refine Bill.smaller (g := fun t => difZ y t 1) ⟨?_, ?_⟩ q (fun t ht => (h t ht).1)
  · have nn : Fell (∀ t ∈ U, 0 ≤ difZ y t 1) := by
      drip t ht; exact (h t ht).2
    rainof [p, nn]
    intro _ s n; exact ⟨(smooth_dif s 1).liftsOn, n⟩
  · have e : Fell (y 1 - y 0 = tally (fun t => difZ y t 1)) := by
      rainof [p]
      exact sub_boxU stop
    cost [e, z, d]

end

/-!
## Crossing estimate

Inverse-gap spike profile in a coordinate y that crosses the equator
transversely. Use the derivative of an asinh (plus a constant) of y,
which gives the profile times y'. Insert a bounded companion factor
for the sign, so as not to count crossings. Absorb resulting logs
with m⁻¹.
-/

section

variable [Zoom]

theorem log_bound {m x : K} (hm : 0 < m) (l : m^2010 ≤ x) (r : x ≤ m⁻¹^2010) :
    |K.log x| ≤ 4020 * K.sqrt m⁻¹ := by
  have a := K.log_le_log (pow_pos hm _) l
  have b := K.log_le_log ((pow_pos hm _).trans_le l) r
  rw [K.log_pow] at a
  rw [K.log_pow, K.log_inv] at b
  have h := congrArg K.log (K.sq_sqrt (inv_nonneg.mpr hm.le))
  rw [K.log_pow, K.log_inv] at h
  have e := K.add_one_le_exp (.log (K.sqrt m⁻¹))
  rw [K.exp_log (K.sqrt_pos.mpr (inv_pos.mpr hm))] at e
  norm_num only [Nat.cast_ofNat] at a b h
  exact abs_le.mpr ⟨by linarith only [a, h, e], by linarith only [b, h, e]⟩

def rootD (m y : K) := K.sqrt ((m^1001)^2 + y^2)

def arcD (m y : K) := K.log (rootD m y + y)

theorem root_spec {m : K} (hm : 0 < m) (y : K) :
    0 < rootD m y ∧
    0 < rootD m y + y ∧
    (rootD m y + y) * (rootD m y - y) = (m^1001)^2 := by
  have p := pow_pos (pow_pos hm 1001) 2
  have s := K.sq_sqrt (add_nonneg p.le (sq_nonneg y))
  unfold rootD
  have n := K.sqrt_pos.mpr (p.trans_le (le_add_of_nonneg_right (sq_nonneg y)))
  refine ⟨n, ?_, ?_⟩
  · rw [← neg_lt_iff_pos_add]
    exact lt_of_pow_lt_pow_left₀ 2 n.le (by rw [neg_sq, s]; exact lt_add_of_pos_left _ p)
  · rw [← sq_sub_sq, s, add_sub_cancel_right]

def toll (m : K) (y z : K → K) (u : K) :=
  z u * arcD m (y u) + m⁻¹ * u

variable [GenericTheory] [ElemTheory]

theorem toll_smooth {m : K} (hm : 0 < m) {y z : K → K} (a : SmoothZ y U) (b : SmoothZ z U) :
    SmoothZ (toll m y z) U := by
  have k := KModel.compactZ_Icc (0 : K) 1
  have r : SmoothZ (fun t => rootD m (y t)) U :=
    ((SmoothZ.const _).add (a.pow 2)).sqrt k fun t _ => by positivity
  exact (b.mul ((r.add a).log k fun _ _ => (root_spec hm _).2.1.ne')).add
    ((SmoothZ.const _).mul .id')

omit [GenericTheory] in
theorem toll_dif [ArcTheory] {m : K} (hm : 0 < m) {y z : K → K}
    (a : SmoothZ y U) (b : SmoothZ z U) {u : K} (hu : u ∈ U) :
    difZ (toll m y z) u 1 = difZ z u 1 * arcD m (y u) +
      z u * (difZ y u 1 / rootD m (y u)) + m⁻¹ := by
  have h : HolAt y u := ⟨_, a.choose_spec.hol u hu⟩
  have k : HolAt z u := ⟨_, b.choose_spec.hol u hu⟩
  unfold toll arcD rootD
  have ⟨r, p, _⟩ := root_spec hm (y u)
  unfold rootD at r p
  apply HasDifZ.difZ
  zdiff [h, k]
  · norm_num only [zero_mul, zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    congr 3
    generalize K.sqrt _ = s at *
    field_simp
    ring
  · positivity
  · exact p.ne'

end

section

variable [Overcast] {m : HK}

theorem arc_bound {y : HK} (hm : Fell (0 < m)) (h : m ≺ᶜ 1) (k : y ≲ᶜ 1) :
    arcD m y ≺ᶜ m⁻¹ := by
  have r : rootD m y ≲ᶜ 1 := by unfold rootD; cost [h, k]
  have a := hm.mono (fun t => root_spec t y)
  have b : Fell (m^2010 ≤ rootD m y + y) := by cost [hm, h, k, r, a]
  have c : Fell (rootD m y + y ≤ m⁻¹^2010) := by cost [hm, h, k, r]
  have l : Fell (|arcD m y| ≤ 4020 * K.sqrt m⁻¹) := by
    rainof [hm, b, c]; exact log_bound
  cost [l, h, hm]

variable [ArcTheory] [GenericTheory] [IntegrationTheory] [TransferTheory] [FilterTheory]
  [ElemTheory]

theorem crossing (hm : Fell (0 < m)) (h : m ≺ᶜ 1)
    {y z : [Drop] → K → K} {t : HK} (ht : t ≲ᶜ 1)
    (a : Fell (SmoothZ y U)) (b : Fell (SmoothZ z U))
    (q : ∀ u : HK, Moment u →
      y u ≲ᶜ 1 ∧ z u ≲ᶜ 1 ∧ difZ z u 1 ≲ᶜ 1 ∧ Fell (0 ≤ z u * difZ y u 1) ∧
      t ≲ᶜ |t| * |y u| + z u * difZ y u 1) :
    Bill m⁻¹ (fun u => |t| / (m^1001 + |y u|)) := by
  have k (u : HK) (hu : Moment u) : toll m y z u ≲ᶜ m⁻¹ := by
    obtain ⟨x, c, _⟩ := q u hu
    unfold toll
    cost [arc_bound hm h x, c, hu.info]
  refine primitive_U ?_ (k 0 morning) (k 1 evening) ?_ ?_
  · rainof [hm, a, b]; exact fun p => toll_smooth p
  · rainof [hm, a]
    intro _ p l
    refine ⟨?_, fun _ _ => by positivity⟩
    exact (.const _ : LiftsOn ..).div ((LiftsOn.const _).add l.liftsOn.abs)
      fun _ _ => ne_of_gt (by positivity)
  intro u hu
  obtain ⟨x, _, g, j, k'⟩ := q u hu
  have d := (hm.and (a.and (b.and hu.fell))).mono
    (fun l => toll_dif l.1 l.2.1 l.2.2.1 l.2.2.2)
  unfold rootD at d
  cost [d, hm, h, g, j, k', arc_bound hm h x, ht]

theorem landing (hm : Fell (0 < m)) (h : m ≺ᶜ 1) {t : HK} (ht : t ≲ᶜ 1) :
    Bill m⁻¹ (fun u => |t| / (m^1001 + |t - t * u|)) := by
  let d : HK := if t < 0 then 1 else -1
  refine crossing hm h (y := fun u => t - t * u) (z := fun _ => d) ht
    (.of_forall (.sub (.const _) (.mul (.const _) .id'))) (.of_forall (.const _)) ?_
  intro u hu
  have a : Fell (|d| = 1 ∧ d * -t = |t|) := by
    apply Fell.of_forall
    intro _
    unfold d
    split
    · simp [abs_of_neg ‹_›]
    · simp [abs_of_nonneg (le_of_not_gt ‹_›)]
  have r : Fell (difZ (fun _ => d) u 1 = 0 ∧ difZ (fun v => t - t * v) u 1 = -t) := by
    apply Fell.of_forall
    intro _
    constructor <;> apply HasDifZ.difZ
    · zdiff
    · zdiff; ring
  cost [r, a, ht, hu.info]

end

section

variable [Zoom] {s : K} {g : Background K} {z : Phase K} {t u : K}

theorem dt_prefix {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : K → A} {a : A}
    (h : HasDifZ f (t * u) 1 a) :
    HasDifZ (fun v => f (t * v)) u 1 (t • a) := by
  refine (h.dir_smul t).congr_line (Filter.Eventually.of_forall fun v => ?_)
  simp only [smul_eq_mul, mul_one, mul_add, mul_comm t v]

theorem through_path [GenericTheory] {B RB : Type} [Reps B RB] [Arcs B]
    {f : Data → B} (h : SmoothZ f (path z t)) :
    SmoothZ (fun u => f (z, t * u)) U :=
  h.comp (smooth_prefix z t) (KModel.compactZ_Icc ..) fun _ hu => ⟨_, hu, rfl⟩

theorem upper_dif [ElemTheory] (p : ExpOK (t * u)) (q : ExpOK (-(t * u))) (c : K) :
    let f := fun v => flight s g z (t * v)
    difZ (fun v => (f v).d 2) u 1 = t * ((f u).k s * (f u).u 2) ∧
    difZ (fun v => c * (f v).u 2) u 1 = c * (t * ((f u).k s * -(f u).d 2)) := by
  obtain ⟨h, k⟩ := flight_directions s g z p q
  refine ⟨?_, ?_⟩
  · convert (dt_prefix (h.apply 2)).difZ using 1
    simp [Flight.dDot, axial, vec3]
  · convert! ((dt_prefix (k.apply 2)).const_smul c).difZ using 1
    simp [Flight.uDot, axial, vec3]

def gap (m s : K) (g : Background K) (z : Phase K) (t : K) :=
  m^1001 + |(flight s g z t).d 2|

end

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

structure Trip (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t : HK) : Prop extends Spring m s E g z where
  time : t ≲ᶜ 1

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem part {u : HK} (hu : Moment u) : Trip m s E g z (t * u) :=
  ⟨p.toSpring, by cost [p.time, hu.info]⟩

theorem exp : Fell (ExpOK t ∧ ExpOK (-t)) :=
  (exp_bound p.time).1.and (exp_bound (by cost [p.time])).1

variable [GenericTheory] [ArcTheory] [ElemTheory]

theorem pilot (n : ℕ) : Pilot (watch (.atPt z) t n) (T z.1) s g (fun a => a.1) :=
  p.license.watchPilot t n

theorem flyer : Flyer (.atPt (z, t)) s (fun a => flight s g a.1 a.2) :=
  (p.pilot 0).flyer (clock_tame p.time _)

theorem plane_at : Fell (PlaneAt s g z t) :=
  ((p.pilot 0).atPlane (clock_tame p.time _)).self

theorem plane_radial : srad (jetPlane s g z t).1 - 3 ≺ᶜ 1 := by
  have h := (p.pilot 0).radial (clock_tame p.time _)
  exact h

theorem plane_band : Fell ((jetPlane s g z t).1 ∈ band) := by
  have h := (p.pilot 0).shell (clock_tame p.time _)
  exact h

theorem charts : Fell (Charts s g z t) := p.toSpring.charts p.time

theorem k_one : (flight s g z t).k s - 1 ≺ᶜ 1 := by
  have a : (flight s g z t).κ ≲ᶜ 1 := p.flyer.κ.val
  unfold Flight.k
  cost! [a, p.sm]

theorem high_point :
    let y : HK := (flight s g z t).d 2
    let e : HK := (flight s g z t).u 2
    y ≲ᶜ 1 ∧ e ≲ᶜ 1 ∧ 1 ≲ᶜ |y| + |e| := by
  intro y e
  have h : Fell (y^2 + e^2 = 1 - pitch s g z^2) := by
    rainof [p.plane_at]
    intro _ a
    rw [← flight_pitch (t := t), Flight.c, neg_sq]
    exact a.duo.height
  cost! [h, p.seed.mono Seed.pitch]

theorem gap_info : Fell (m^1001 ≤ gap m s g z t) ∧ gap m s g z t ≲ᶜ 1 := by
  unfold gap
  cost! [p.high_point.1, p.m0]

theorem gap_lifts : Fell (LiftsOn (fun u => gap m s g z (t * u)) U ∧
    ∀ u, 0 < gap m s g z u) := by
  rainof [p.charts, p.pos]
  intro _ c v
  exact ⟨(LiftsOn.const _).add ((through_path c.d).apply 2).liftsOn.abs,
    fun _ => by unfold gap; positivity⟩

theorem gap_bill [IntegrationTheory] [TransferTheory] [FilterTheory] :
    Bill m⁻¹ (fun u => |t| / gap m s g z (t * u)) := by
  let c : HK := if t < 0 then -1 else 1
  refine crossing p.pos p.small (y := fun u => (flight s g z (t * u)).d 2)
    (z := fun u => c * (flight s g z (t * u)).u 2) p.time
    (p.charts.mono fun a => (through_path a.d).apply 2)
    (p.charts.mono fun a => (SmoothZ.const _).mul ((through_path a.u).apply 2)) ?_
  intro u hu
  have k : Fell (|c| = 1 ∧ c * t = |t|) := by
    apply Fell.of_forall
    intro _
    unfold c
    split
    · simp [abs_of_neg ‹_›]
    · simp [abs_of_nonneg (le_of_not_gt ‹_›)]
  have b := p.part hu
  have d := b.exp.mono fun r => upper_dif (s := s) (g := g) (z := z) r.1 r.2 c
  dsimp only at d
  obtain ⟨a, j, l⟩ := b.high_point
  cost [a, j, l, b.k_one, k, d, p.time]

end Trip

/-- Common unit-budget weight built from the inverse gap at time `t`.
`v=1`: instantaneous cost. `v` equal to full target time:
integrable in normalized path parameter. `v=t`: current time factor, for tank
Hessian bound and its prefix averages. -/
def levy [Zoom] (m s : K) (g : Background K) (z : Phase K) (t v : K) :=
  1 + m * (|v| / gap m s g z t)

namespace Trip

variable [GenericTheory] [ArcTheory] [ElemTheory]
variable (p : Trip m s E g z t)
include p

local notation "L" => levy m s g z t

theorem levy_ge (v : HK) : Fell (1 ≤ L v) := by
  unfold levy
  cost! [p.m0, p.gap_info]

theorem levy_act {v : HK} (k : v ≲ᶜ 1) :
    Fell (1 ≤ L v) ∧ v * L 1 ≲ᶜ L v ∧ L v ≲ᶜ L 1 := by
  refine ⟨p.levy_ge v, ?_⟩
  unfold levy
  cost [p.m0, p.gap_info, k]

theorem levy_self :
    Fell (1 ≤ L t) ∧ t * L 1 ≲ᶜ L t ∧ L t ≲ᶜ L 1 :=
  p.levy_act p.time

theorem levy_one :
    Fell (1 ≤ L 1) ∧ L 1 ≲ᶜ 1 / m^1000 := by
  refine ⟨p.levy_ge 1, ?_⟩
  unfold levy
  cost [p.m0, p.gap_info]

theorem plane_gap :
    CSame (cup m (jetPlane s g z t).1) (gap m s g z t) := by
  have h : Fell ((jetPlane s g z t).1 3 =
      srad (jetPlane s g z t).1 * (flight s g z t).d 2) := by
    rainof [p.plane_at]
    intro _ a; rw [a.rad]; rfl
  unfold gap
  cost [p.m0, h, p.plane_radial]

theorem gap_sub (x : [Drop] → K4) :
    gap m s g z t ≲ᶜ cup m x + size (x - (jetPlane s g z t).1) ∧
    cup m x ≲ᶜ gap m s g z t + size (x - (jetPlane s g z t).1) := by
  have h : Fell (|x 3 - (jetPlane s g z t).1 3| ≤ size (x - (jetPlane s g z t).1)) :=
    .of_forall (BigZ.abs_apply_le_size (x - (jetPlane s g z t).1) 3)
  cost [p.plane_gap, p.m0, h, p.gap_info.1]

variable {x : [Drop] → K4}

theorem gap_near (h : size (x - (jetPlane s g z t).1) ≲ᶜ m^1998) :
    CSame (cup m x) (gap m s g z t) := by
  cost [p.gap_sub x, p.gap_info.1, h, p.m0]

theorem levy_mist (h : CSame (cup m x) (gap m s g z t)) :
    mist m x ≲ᶜ m^1998 * L 1 := by
  unfold levy; cost [h, p.m0, p.gap_info.1]

theorem levy_hail (h : CSame (cup m x) (gap m s g z t)) :
    hail m x ≲ᶜ m^997 * L 1 := by
  cost [p.levy_mist h, p.m0]

theorem levy_part {u : HK} (hu : Moment u) :
    levy m s g z (t * u) (t * u) ≲ᶜ levy m s g z (t * u) t := by
  unfold levy
  cost [hu.info, (p.part hu).gap_info.1, p.m0]

variable [IntegrationTheory] [TransferTheory] [FilterTheory]

theorem bill : Bill 1 (fun u => levy m s g z (t * u) t) :=
  Bill.one.add ((p.gap_bill.scale (b := m) (by cost [p.pos])).mono (by cost []))

theorem self_bill : Bill 1 (fun u => levy m s g z (t * u) (t * u)) := by
  refine p.bill.smaller ?_ (fun _ => p.levy_part)
  rainof [p.gap_lifts, p.pos]
  intro _ h k
  have a : LiftsOn (fun v => t * v) U := .mul (.const _) .id
  refine ⟨.add (.const _) (.mul (.const _) (a.abs.div h.1 (fun _ _ => (h.2 _).ne'))), ?_⟩
  intro u _
  unfold levy; have := h.2 (t * u); positivity

end Trip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
