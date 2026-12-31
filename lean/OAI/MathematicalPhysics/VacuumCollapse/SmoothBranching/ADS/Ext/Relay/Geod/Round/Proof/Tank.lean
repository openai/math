module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Smooth

/-!
# Flight through a narrow band

One trial trajectory supplies an actual trajectory and
a common stability tank for perturbations (ray settings, even
off cone; and background metric).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped KArith.Vector

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-!
## Restart and fuel for the round calculation

Exact flow identities, and rescaling the stability tube.
-/

section

variable [Zoom] {g : Background K} {z : Phase K} {t u : K}

theorem here {u} (h : Reaches g z t) (hu : u ∈ uIcc 0 t) : Reaches g z u :=
  h.flow.mono (uIcc_subset_uIcc_left hu)

theorem run_again [SolveTheory] (ht : Reaches g z t) (hu : Reaches g z u) :
    sail g (sail g z t) (u - t) = sail g z u := by
  let lo := min t u
  let hi := max t u
  have L : Reaches g z lo := by dsimp [lo]; cases le_total t u <;> simp [*]
  have H : Reaches g z hi := by dsimp [hi]; cases le_total t u <;> simp [*]
  have path : FlowZ (fun _ => ham g) (sail g z) (Icc (min 0 lo) (max 0 hi)) := by
    refine .of_split (L.flow.mono ?_) (H.flow.mono ?_) ⟨min_le_left .., le_max_left ..⟩
    · exact fun x h => ⟨h.1.1, le_trans h.2 (le_max_left ..)⟩
    · exact fun x h => ⟨(min_le_left ..).trans h.2, h.1.2⟩
  have run : FlowZ (fun _ => ham g) (fun s => sail g z (t + s)) (uIcc 0 (u - t)) := by
    simpa using path.affine (a := t) (c := 1) (J := uIcc 0 (u - t)) (by
      intro s hs
      simp only [mul_one]
      have e : t + s ∈ uIcc t u := by
        have h : Monotone (t + ·) := monotone_const.add monotone_id
        simpa using h.mapsTo_uIcc hs
      exact ⟨(min_le_right ..).trans e.1, e.2.trans (le_max_right ..)⟩)
  simpa [sail_def] using run.flow_eq (a := 0) (b := u - t) (Subset.refl _)

theorem part (t : K) (hu : u ∈ Icc (0 : K) 1) : t * u ∈ uIcc 0 t := by
  rcases le_total 0 t with h|h
  · rw [uIcc_of_le h]
    exact ⟨mul_nonneg h hu.1, mul_le_of_le_one_right h hu.2⟩
  · rw [uIcc_of_ge h]
    constructor
    · simpa using mul_le_mul_of_nonpos_left hu.2 h
    · exact mul_nonpos_of_nonpos_of_nonneg h hu.1

open Filter

theorem price_top (x : K) : ∀ᶠ h in atTop, Price (-h) x :=
  let ⟨p, h⟩ := exists_price x
  (eventually_ge_atTop (-p)).mono (fun _ h' => h.mono (neg_le.mp h'))

theorem low_top {x : K} (hx : x ≠ 0) : ∀ᶠ h in atTop, Low h x :=
  let ⟨p, h⟩ := exists_low hx
  (eventually_ge_atTop p).mono (fun _ h' => h.mono h')

structure Fund (w : Scale) (B : ℝ) (r : K) (L : K → K) (g : Background K)
    (z : Phase K) (t : K) : Prop where
  reach : Reaches g z t
  tank : Tank w (K.real B) r L g (track g z t) t
  total : PrefixBudget (K.real B) L

namespace Fund

variable {w : Scale} {B : ℝ} {r : K} {L : K → K}

variable [GenericTheory]

theorem safe (o : Fund w B r L g z t) : ∃ h, Safe h w g z t := by
  obtain ⟨e, _, hol⟩ := o.tank.breathes
  have rx := mul_pos o.tank.pos_r o.tank.pos_x
  apply Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 0, price_top w.x, price_top w.p,
    low_top o.tank.pos_x.ne', low_top o.tank.pos_p.ne', low_top rx.ne',
    eventually_ge_atTop e] with h nh px pp lx lp lr le
  refine ⟨nh, ⟨px, pp, lx, lp⟩, o.reach, ⟨_, _, _, o.tank, o.total, lr⟩,
    fun u hu => (hol _ ⟨u, hu, ?_⟩).mono (disc_anti le)⟩
  rw [sub_self, Cart.size_zero]
  exact rx.le

variable [Theory] {k : K}

omit [GenericTheory] in
theorem path_retime (h : Reaches g z t) (hk : k ≠ 0) (hu : u ∈ Icc (0 : K) 1) :
    track g (rescale k z) (t / k) u = rescale k (track g z t u) := by
  unfold track
  rw [div_mul_eq_mul_div]
  exact ((here h (part _ hu)).scale hk).2

theorem retimed (o : Fund (scale 1) B r L g z t) (hk : k ≠ 0) :
    Fund (scale k) B r L g (rescale k z) (t / k) := by
  have h : Reaches g (rescale k z) (t / k) := (o.reach.scale hk).1
  let b := o.tank
  refine ⟨h, ⟨b.pos_x, abs_pos.mpr hk, b.one_le, b.pos_r, b.le_one, b.major, b.lifts_major, b.budget,
    h.trackFlow.lifts, ?_, ?_, ?_, ?_⟩, o.total⟩
  · simpa [Scale.time, scale, abs_mul, abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hk)] using b.time
  · intro u hu
    rw [path_retime o.reach hk hu]
    change size (k • _) ≤ _ * |k|
    rw [Cart.size_smul, mul_comm]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa [scale] using b.momentum hu
  · have : tube (scale k) r (track g (rescale k z) (t / k)) =
        tube (scale 1) r (track g z t) := by
      ext x
      refine exists_congr fun u => and_congr_right fun hu => ?_
      rw [path_retime o.reach hk hu]; rfl
    simpa [this] using b.breathes
  · intro u x hu hx
    rw [path_retime o.reach hk hu] at hx
    have a := b.bounds hu hx
    exact ⟨a.det_ne, a.val, a.inv, a.grad, a.hess⟩

end Fund

theorem tank_mono {w : Scale} {B C r : K} {L : K → K} {c}
    (o : Tank w B r L g c t) (bc : B ≤ C) : Tank w C r L g c t :=
  { o with
    one_le := o.one_le.trans bc
    budget := o.budget.trans bc
    time := o.time.trans bc
    momentum hu := (o.momentum hu).trans (mul_le_mul_of_nonneg_right bc o.pos_p.le)
    bounds hu hx :=
      let b := o.bounds hu hx
      { b with val := b.val.trans bc, inv := b.inv.trans bc, grad := b.grad.trans bc }}

theorem Fund.fuel [GenericTheory] [Theory] {B : ℝ} {C r : K} {L : K → K}
    (o : Fund (scale 1) B r L g z t) (bc : K.real B ≤ C) : Fuel g z t C r where
  scale _ h := (o.reach.scale h).2
  reach _ h := (o.reach.scale h).1
  tank _ h :=
    let f := o.retimed h
    ⟨_, tank_mono f.tank bc, fun _ hu => (f.total _ hu).trans bc⟩
  safe _ h := (o.retimed h).safe
  paid k h hk pay nh low hol := by
    let f := o.retimed hk
    have low' : Low h (r * (scale k).x) := by simpa [scale] using low
    refine ⟨nh, pay, f.reach, ⟨_, _, _, f.tank, f.total, low'⟩, fun u hu => ?_⟩
    rw [path_retime o.reach hk hu]
    exact hol _ (part t hu)
  unitReach := o.reach
  unitSafe := o.safe

end

/-!
## Early clearance on the trial flight
-/

section

variable [Zoom] [GenericTheory]

theorem radius_lip (x y : K4) :
    |srad x - srad y| ≤ 3 * size (x - y) := by
  have nx : 0 ≤ srad x := K.sqrt_nonneg _
  have ny : 0 ≤ srad y := K.sqrt_nonneg _
  rcases (add_nonneg nx ny).eq_or_lt with h|h
  · obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg nx ny).mp h.symm
    rw [a, b, sub_zero, abs_zero]; exact mul_nonneg (by norm_num) (Cart.size_nonneg _)
  apply le_of_mul_le_mul_right _ h
  rw [← abs_of_pos h, ← abs_mul, abs_of_pos h, mul_comm (_ - _), ← sq_sub_sq, radial_sq, radial_sq]
  have d : ksp x ⬝ᵥ ksp x - ksp y ⬝ᵥ ksp y = ksp (x - y) ⬝ᵥ (ksp x + ksp y) := by
    change _ = (ksp x - ksp y) ⬝ᵥ _
    rw [dotProduct_add, sub_dotProduct, sub_dotProduct, dotProduct_comm (ksp y) (ksp x)]
    ring
  rw [d]
  simpa [mul_assoc] using BigZ.abs_dotProduct_le_of_le (size_space (x - y))
    ((Cart.size_add_le _ _).trans (add_le_add (size_radius x) (size_radius y)))

theorem top_lip (x y : K4) : |x 3 - y 3| ≤ size (x - y) :=
  BigZ.abs_apply_le_size (x - y) 3

end

section

variable [Overcast] [GenericTheory]
variable {A : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]

theorem via (x y z : [Drop] → A) :
    Fell (size (x - z) ≤ size (x - y) + size (y - z)) := by
  apply Fell.of_forall
  intro _
  simpa only [sub_add_sub_cancel] using Cart.size_add_le (x - y) (y - z)

theorem swap_size (x y : [Drop] → A) :
    Fell (size (x - y) = size (y - x)) :=
  Fell.of_forall (by intro _; rw [← neg_sub, Cart.size_neg])

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

variable [GenericTheory] [ArcTheory] [ElemTheory]

namespace Trip

variable (p : Trip m s E g z t)
include p

omit [GenericTheory] [ArcTheory] [ElemTheory] in
theorem start_at : Fell ((jetPlane s g z 0).1 = z.1) := by
  rainof [p.ne, p.here.rad_ne]
  intro _; exact plane_start s g z

theorem tangent_cost : size (jetTangent s g z t) ≲ᶜ 1 := by
  have h := ((p.pilot 0).tangent (clock_tame p.time _)).bound; exact h

theorem plane_momentum : size (jetPlane s g z t).2 ≲ᶜ 1 := by
  have h : size ((jetPlane s g z t).2 - 0) ≲ᶜ 1 := by
    have k := ((p.pilot 0).tame (clock_tame p.time _)).snd.bound; exact k
  simpa only [sub_zero] using h

theorem plane_R :
    R s (jetPlane s g z t).1 - R s z.1 ≲ᶜ t := by
  have j : Fell (R s (jetPlane s g z t).1 - R s z.1 =
      trialR s g z t - trialR s g z 0) := by
    rainof [p.plane_at, p.ne]
    intro _ a n
    rw [trialR_zero, R, a.rad, Flight.radius, add_sub_cancel_left, mul_div_cancel_left₀ _ n]; rfl
  have l : Like (.atPt z) t (fun _ => t) (fun _ => 0) :=
    ⟨.const (by simp_rw [Cart.size_k]; cost [p.time]), .zero,
      .const (by simp_rw [Cart.size_k]; cost [])⟩
  have k : trialR s g z t - trialR s g z 0 ≲ᶜ t :=
    (p.launch.pilot.trialR_like l).diff.val
  cost [k, j]

theorem trial_walk : Fell (SmoothZ (fun u => jetPlane s g z (t * u)) U) :=
  p.charts.mono fun c => through_path c.plane_smooth

omit [GenericTheory] [ArcTheory] in
theorem trial_dif {u : HK} (hu : Moment u) :
    Fell (difZ (fun v => jetPlane s g z (t * v)) u 1 = t • jetTangent s g z (t * u)) :=
  (p.part hu).exp.mono fun h => (dt_prefix (plane_tangent s g z h.1 h.2)).difZ

end Trip

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]

omit [ElemTheory] in
theorem vary_U {A RA : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup RA] [∀ [Drop], Module ℝ RA]
    [∀ [Drop], Reps A RA] [∀ [Drop], RepsCart A RA] {r : HK}
    {y : [Drop] → K → A} {f : [Drop] → K → K}
    (p : Fell (SmoothZ y U)) (q : Bill r f)
    (k : ∀ u : HK, Moment u → size (difZ y u 1) ≲ᶜ f u) :
    size (y 1 - y 0) ≲ᶜ r :=
  CBound.trans (.of_le (p.mono fun h => by rw [sub_boxU stop h]))
    (box_part evening (p.mono fun h => (smooth_dif h 1).liftsOn) q k)

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem plane_move : size ((jetPlane s g z t).1 - z.1) ≲ᶜ t := by
  have k := vary_U p.trial_walk (.const (a := |t|) (by cost []))
    (fun u hu => by
      have j := (p.trial_dif hu).mono fun e => (congrArg size e).trans (Cart.size_smul ..)
      cost [j, (p.part hu).tangent_cost])
  simp only [mul_one, mul_zero] at k
  apply cost_eq (u := (jetPlane s g z t).1 - (jetPlane s g z 0).1)
  · cost +size [k]
  · exact p.start_at.mono fun e => by rw [e]

theorem early_clear {x : [Drop] → K4} (k : t ≺ᶜ 1)
    (h : Fell (size (x - (jetPlane s g z t).1) ≤ 2e-5 * s)) :
    Fell (clear s x) := by
  let y : [Drop] → K4 := (jetPlane s g z t).1
  have b : Fell (|R s x - R s y| ≤ 6e-5) := by
    rainof [h, p.s_pos]
    intro _ b spos
    unfold R; rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos spos,
      div_le_iff₀ spos]
    change size (x - y) ≤ _ at b
    linarith only [radius_lip x y, b]
  have a : R s y - R s z.1 ≺ᶜ 1 := p.plane_R.trans_strict k
  have n : x 3 - z.1 3 ≺ᶜ 1 := by
    cost! +size [p.plane_move, k, h, p.sm, via x y z.1]
  have g := p.seed.mono Seed.good
  unfold good at g
  unfold clear
  cost! [a, b, n, g]

end Trip

end

/-! ## The tank shell condition and tank for the trial flight -/

abbrev units [Zoom] : Scale := scale 1

namespace Grade

variable [Overcast] [GenericTheory] [ArcTheory]

section

variable {A B : [Drop] → Type}
    [∀ [Drop], AddCommGroup A] [∀ [Drop], Module K A]
    [∀ [Drop], Prices A] [∀ [Drop], Arcs A] [∀ [Drop], Cart A]
    [∀ [Drop], AddCommGroup B] [∀ [Drop], Module K B]
    [∀ [Drop], Prices B] [∀ [Drop], Arcs B] [∀ [Drop], Cart B]

theorem pi {ι : Type} [Finite ι] {f : [Drop] → A → ι → B} {n : ℕ}
    {x : [Drop] → A} {d r : HK} (h : ∀ i, Grade n x d r (fun y => f y i)) :
    Grade n x d r f := by
  have a : Fell (HolAt f x) := by
    simp only [Fell, holAt_pi_iff, Filter.eventually_all]
    exact fun i => (h i).hol
  refine ⟨a, fun v hv => pi_cost fun i => cost_eq ((h i).test v hv) ?_⟩
  exact a.mono fun p => p.iterZ_apply i n v

end

variable {g : [Drop] → Background K} {n : ℕ} {x : [Drop] → K4} {r : HK}

theorem grad (h : Grade (n + 1) x 1 r g) : Grade n x 1 r (gradG units g) := by
  apply pi; intro i
  simp only [gradG, units, scale, one_smul]
  exact h.dir (by cost +size [])

theorem hess (h : Grade (n + 2) x 1 r g) : Grade n x 1 r (hessG units g) := by
  apply pi
  intro i
  change Grade n x 1 r (fun y => (1 : K) • difZ (gradG units g) y _)
  simp only [one_smul]
  exact h.grad.dir (by cost +size [])

end Grade

/-- For the prefix Hessian cost we use levy with current time, not
target time. Also scale down its spiking part, to have a better crude
bound for sensitivity estimates. -/
def overhead [Zoom] (m s : K) (g : Background K) (z : Phase K) (t : K) :=
  1 + m^990 * levy m s g z t t

/-- Instantaneous allowance for the larger fixed-radius tank. -/
def room [Zoom] (s : K) (g : Background K) (z : Phase K) (t r : K) :=
  0 < r ∧ r ≤ 1e-5 ∧ (r ≤ 1e-5 * s ∨ 0.095 ≤ |(jetPlane s g z t).1 3|)

namespace Trip

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

variable [GenericTheory] [ArcTheory] [ElemTheory]

variable (p : Trip m s E g z t)
include p

local notation "J" => Prod.fst (jetPlane s g z t)
local notation "O" => overhead m s g z t

theorem overhead_info : Fell (1 ≤ O) ∧ O ≲ᶜ 1 / m^10 := by
  unfold overhead
  cost! [p.levy_self, p.levy_one, p.m0]

variable {x : [Drop] → K4}

theorem near_band (h : Fell (size (x - J) ≤ 2e-5)) : Fell (x ∈ band) := by
  have a : Fell (|srad J - 3| ≤ 0.001) := by cost [p.plane_radial]
  rainof [a, h]
  intro _ k b
  change |srad x - 3| ≤ 0.01
  exact (abs_sub_le _ (srad J) _).trans (by linarith only [radius_lip x J, k, b])

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]

theorem shell_grade {f : [Drop] → Background K} (cf : Climate m s E f)
    {r : HK} (hr : Fell (room s g z t r)) (h : Fell (size (x - J) ≤ r + r)) :
    Port m s E f x ∧ Grade 2 x 1 O f := by
  unfold room at hr
  have a : Fell (size (x - J) ≤ 2e-5) := by
    rainof [h, hr.right.left]; intro _ u v; linarith only [u, v]
  have b := cf.port (p.near_band a)
  refine ⟨b, ?_⟩
  by_cases k : Fell (clear s x)
  · exact (b.clear2 k).mono (by cost [p.overhead_info.1])
  rcases fell_or.mp hr.right.right with n|n
  · have d : Fell (size (x - J) ≤ 2e-5 * s) := by
      rainof [h, n]; intro _ u v; linarith only [u, v]
    by_cases e : t ≺ᶜ 1
    · exact False.elim (k (p.early_clear e d))
    have e' : 1 ≲ᶜ t := not_not.mp e
    apply b.full2.mono
    unfold overhead levy
    cost [p.m0, p.s0, p.gap_sub x, p.gap_info.1, d, e', b.cup_pos,
      show Fell (0 ≤ size (x - J)) from .of_forall (Cart.size_nonneg _)]
  · exact False.elim (k (by
      rainof [a, n]
      intro _ u v
      refine .inr ?_
      have l := abs_sub_le (J 3) (x 3) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at l
      linarith only [top_lip x J, l, u, v]))

omit [SolveTheory] in
theorem overhead_bill : Bill 1 (fun u => overhead m s g z (t * u)) :=
  Bill.one.add ((p.self_bill.scale (b := m^990) (by cost [p.pos])).mono (by cost [p.m0]))

theorem shell_bounds {f : [Drop] → Background K} (cf : Climate m s E f)
    {r : HK} (hr : Fell (room s g z t r)) (h : Fell (size (x - J) ≤ r + r))
    {C : HK} (q : Plenty C) :
    Fell (x ∈ band ∧ Bounds units (C^2) (C * O) f x) := by
  obtain ⟨b, k⟩ := p.shell_grade cf hr h
  apply b.band.and
  rainmk
  · exact b.regular
  · cost [b.full0.val, q.info]
  · cost [b.inverse, q.info]
  · cost [b.full1.grad.val, q.info]
  · cost [k.hess.val, q.info, p.overhead_info.1]

end Trip

section

variable [Zoom]

def pathTrial (s : K) (g : Background K) (z : Phase K) (t u : K) :=
  jetPlane s g z (t * u)

structure Center (s : K) (g : Background K) (z : Phase K) (t r : K)
    (c : K → Phase K) : Prop where
  lifts : LiftsOn c U
  close (u) : u ∈ U → size (c u - pathTrial s g z t u) ≤ r

/-- Shared stability tank on the narrow band, valid for all admissible
metrics, elapsed target times in a suitable range, and centers following
the *single* trial of the reference ray. -/
structure LicenseTank (m s E : K) (g : Background K) (z : Phase K)
    (t r B : K) (L : K → K) : Prop where
  pos : 0 < r
  total : PrefixBudget B L
  thru (f c v) : Profile m s E f → Center s g z t r c → |v| ≤ |t| + 1 →
    Tank units B r L f c v

variable {m s E : K} {g : Background K} {z : Phase K} {t r B : K} {L : K → K}

theorem center_trial [GenericTheory] (h : SmoothZ (pathTrial s g z t) U) (hr : 0 < r) :
    Center s g z t r (pathTrial s g z t) where
  lifts := h.liftsOn
  close _ _ := by rw [sub_self, Cart.size_zero]; exact hr.le

theorem breathes_sub {a b : Set K4} (h : Breathes g b) (k : a ⊆ b) : Breathes g a := by
  obtain ⟨e, f, p⟩ := h
  refine ⟨e, f.mono ?_, fun x hx => p x (k hx)⟩
  rintro y ⟨x, hx, d⟩; exact ⟨x, k hx, d⟩

theorem license_tank [GenericTheory]
    (p : 0 < r ∧ r ≤ 1)
    (b : |t| + 1 ≤ B)
    (l : LiftsOn L U) (n : ∀ u ∈ U, 1 ≤ L u) (h : PrefixBudget B L)
    (z' : ∀ u ∈ U, r + size (jetPlane s g z (t * u)).2 ≤ B)
    (k : ∀ u ∈ U, ∀ f, Profile m s E f → ∀ x, size (x - (jetPlane s g z (t * u)).1) ≤ r + r →
      x ∈ band ∧ Bounds units B (L u) f x) :
    LicenseTank m s E g z t r B L where
  pos := p.1
  total := h
  thru f c v hf hc hv := by
    have d {u x} (hu : u ∈ U) (hx : size (x - (c u).1) ≤ r * units.x) :
        x ∈ band ∧ Bounds units B (L u) f x := by
      apply k u hu f hf
      have a : size (x - (c u).1) ≤ r := by simpa [units, scale] using hx
      have e : size ((c u).1 - (jetPlane s g z (t * u)).1) ≤ r :=
        (BigZ.size_fst_le (c u - jetPlane s g z (t * u))).trans (hc.close u hu)
      simpa only [sub_add_sub_cancel] using
        (Cart.size_add_le _ _).trans (add_le_add a e)
    refine ⟨one_pos, abs_pos.mpr one_ne_zero,
      (le_add_of_nonneg_left (abs_nonneg _)).trans b,
      p.1, p.2, n _, l, ?_, hc.lifts, ?_, ?_, ?_, fun hu hx => (d hu hx).2⟩
    · simpa only [one_mul] using h 1 stop
    · simpa [units, scale, Scale.time] using hv.trans b
    · intro u hu
      have e : size ((c u).2 - (jetPlane s g z (t * u)).2) ≤ r :=
        (BigZ.size_snd_le (c u - jetPlane s g z (t * u))).trans (hc.close u hu)
      simpa [units, scale] using (Cart.size_add_le _ _).trans
        ((add_le_add e le_rfl).trans (z' u hu))
    · apply breathes_sub hf.breathes
      rintro x ⟨u, hu, hx⟩
      exact (d hu hx).1

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

structure Charter (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t r : HK) where
  B : ℝ
  L : [Drop] → K → K
  last : L 1 ≲ᶜ 1 / m^10
  license : Fell (LicenseTank m s E g z t r (K.real B) L)

namespace Trip

variable (p : Trip m s E g z t)
  [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]
include p

theorem large_tank {r C : HK} (hr : ∀ u : HK, Moment u → Fell (room s g z (t * u) r))
    (q : Plenty C) :
    Fell (LicenseTank m s E g z t r (C^2) (fun u => C * overhead m s g z (t * u))) := by
  have a := hr 1 evening
  unfold room at a
  have b : Fell (0 < r ∧ r ≤ 1) := by cost! [a.left, a.right.left]
  have v : Fell (|t| + 1 ≤ C^2) := by cost [p.time, q.info]
  have n : Fell (∀ u ∈ U, 1 ≤ C * overhead m s g z (t * u)) := by
    drip u hu; cost [q.info, (p.part hu).overhead_info.1]
  have k : Fell (PrefixBudget (C^2) (fun u => C * overhead m s g z (t * u))) := by
    unfold PrefixBudget
    drip u hu
    simp_rw [← mul_assoc]
    change Fell (tally (fun v => C * overhead m s g z (t * u * v)) ≤ _)
    simp_rw [tally_mul]
    cost [q.info, (p.part hu).overhead_bill.total]
  have l : Fell (∀ u ∈ U, r + size (jetPlane s g z (t * u)).2 ≤ C^2) := by
    drip u hu; cost [b, q.info, (p.part hu).plane_momentum]
  have d : Fell (∀ u ∈ U, ∀ f, Profile m s E f → ∀ x, size (x - (jetPlane s g z (t * u)).1) ≤ r + r →
      x ∈ band ∧ Bounds units (C^2) (C * overhead m s g z (t * u)) f x) := by
    drip u hu f hf x hx
    exact (p.part hu).shell_bounds ⟨p.small, hf⟩ (hr u hu) hx q
  rainof [b, v, p.overhead_bill.ok, n, k, l, d]
  intro _ b' v' o n' k' l' d'
  exact license_tank b' v' ((LiftsOn.const _).mul o.1) n' k' l' d'

theorem has_charter {r : HK} (hr : ∀ u : HK, Moment u → Fell (room s g z (t * u) r)) :
    Nonempty (Charter m s E g z t r) := by
  obtain ⟨c, _, l⟩ := plenty_exists (p := fun c =>
      LicenseTank m s E g z t r (c^2) (fun u => c * overhead m s g z (t * u)))
    fun _ => p.large_tank hr
  refine ⟨⟨c^2, fun u => K.real c * overhead m s g z (t * u), ?_, ?_⟩⟩
  · simp only [mul_one]; cost [p.overhead_info, real_cost c]
  · simpa only [map_pow] using l

noncomputable def charter : Charter m s E g z t (1e-5 * s) :=
  Classical.choice (p.has_charter (by
    intro u hu
    unfold room
    apply Fell.and (by cost [p.s_pos])
    apply Fell.and (by cost [p.sm])
    exact .of_forall (.inl le_rfl)))

end Trip

end

/-! ## Smoothness of the Hamiltonian field -/

section

variable [Zoom] {A RA : Type} [Reps A RA] [Arcs A] [KClose A]
    {n : ℕ} {M : A → KMat n n} {D : Set A}

theorem smooth_mv {v : A → KV n} (h : SmoothZ M D) (p : SmoothZ v D) :
    SmoothZ (fun x => M x *ᵥ v x) D :=
  .pi fun i => smooth_dot (.pi (fun j => h.entry i j)) p

theorem smooth_det (h : SmoothZ M D) : SmoothZ (fun x => (M x).det) D := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => .mul (.const _) (.prod fun i _ => h.entry (σ i) i)

theorem smooth_adj (h : SmoothZ M D) : SmoothZ (fun x => (M x).adjugate) D := by
  refine .matrix fun i j => ?_
  simp only [Matrix.adjugate_apply]
  refine smooth_det (.matrix fun k l => ?_)
  by_cases e : k = j
  · subst k; simp only [Matrix.updateRow_self]; exact .const _
  · simp only [Matrix.updateRow_ne e]; exact h.entry k l

variable [KModel A] [GenericTheory] [ArcTheory]

theorem smooth_inv (h : SmoothZ M D) (k : CompactZ D) (d : ∀ x ∈ D, (M x).det ≠ 0) :
    SmoothZ (fun x => (M x)⁻¹) D := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact ((smooth_det h).inv k d).smul (smooth_adj h)

structure Medium (g : Background K) : Prop where
  smooth : SmoothZ g band
  det : ∀ x ∈ band, (g x).det ≠ 0

variable [TransferTheory] [FilterTheory]

theorem Medium.ham_smooth {g : Background K} (p : Medium g) {a : A → Phase K}
    (c : SmoothZ a D) (k : CompactZ D) (h : MapsTo (fun x => (a x).1) D band) :
    SmoothZ (fun x => ham g (a x)) D := by
  have i := smooth_inv (p.smooth.comp c.fst k h) k fun _ hx => p.det _ (h hx)
  have v : SmoothZ (fun x => vel g (a x)) D := (smooth_mv i c.snd).neg
  refine v.pair (.pi fun j => ?_)
  have l := (smooth_dif p.smooth (Pi.single j 1)).comp c.fst k h
  exact smooth_divc (smooth_dot v (smooth_mv l v)).neg 2

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
  [GenericTheory] [ArcTheory] [ElemTheory]

theorem Climate.medium (p : Climate m s E g) : Fell (Medium g) := by
  rainmk
  · rainof [p.breathes]
    rintro _ ⟨e, h, k⟩
    exact ⟨e, ⟨h, k⟩⟩
  · drip y hy
    exact (p.port hy).regular

end

/-! ## Integral stability and actual trajectories -/

section

variable [Zoom]

theorem un_units (z : Phase K) : units.un z = z := by
  simp [Scale.un, units, scale]

theorem residual_units [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    {c : K → Phase K} (h : SmoothZ c U) (g : Background K) (z : Phase K) (t : K)
    {u : K} (hu : u ∈ U) :
    residual units g c z t u = size (c 0 - z +
      integralZ (boxZ 0 u) (fun v => difZ c v 1 - t • ham g (c v))) := by
  rw [residual, un_units, defectZ, integralZ_sub, ← sub_boxU hu h]; congr 1; abel

end

variable [Overcast]

structure Guided (g : [Drop] → Background K) (b : [Drop] → Data)
    (c : [Drop] → K → Phase K) (e : HK) : Prop where
  reach : Fell (Reaches g b.1 b.2)
  close {u : HK} : Moment u → size (track g b.1 b.2 u - c u) ≲ᶜ e

section

variable {g : [Drop] → Background K} {b : [Drop] → Data}
    {c : [Drop] → K → Phase K} {e : HK}

variable [GenericTheory]

theorem success_bound {a : HK} (ha : a ≲ᶜ e)
    (h : Fell (Success units g c b.1 b.2 a)) : Guided g b c e where
  reach := h.mono Success.reach
  close {u} hu := by
    refine CBound.trans (.of_le ?_) ha
    rainof [h, hu.fell]
    intro _ p k
    rw [abs_of_nonneg (Cart.size_nonneg _)]
    exact (by simpa only [un_units] using p.close u k : _ ≤ a).trans (le_abs_self _)

variable [Theory] {B : ℝ} {L : [Drop] → K → K} {r : HK}

theorem ivp_step (tank : Fell (Tank units (K.real B) r L g c b.2))
    (little : e ≺ᶜ r)
    (h : ∀ u : HK, Moment u → residual units g c b.1 b.2 u ≲ᶜ e) :
    Guided g b c e := by
  obtain ⟨C, st⟩ := stability B
  obtain ⟨a, a1, _, k⟩ := uniform_U (f := residual units g c b.1 b.2) (g := fun _ => |e|)
    fun u hu => by cost [h u hu]
  have l : K.real C * (a * |e|) ≲ᶜ e := by cost [a1, real_cost C]
  have v : Fell (K.real C * (a * |e|) ≤ r) := by cost [tank.mono Tank.pos_r, l, little]
  refine success_bound (a := K.real C * (a * |e|) / 2) (by cost [l]) ?_
  rainof [tank, k, v]
  exact st.ivp

variable [ArcTheory] [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory]

theorem ivp (tank : Fell (Tank units (K.real B) r L g c b.2))
    (little : e ≺ᶜ r)
    (s : Fell (SmoothZ c U)) (lift : Fell (LiftsOn (fun u => ham g (c u)) U))
    (init : size (c 0 - b.1) ≲ᶜ e)
    {f : [Drop] → K → K} (q : Bill e f)
    (d : ∀ u : HK, Moment u → size (difZ c u 1 - b.2 • ham g (c u)) ≲ᶜ f u) :
    Guided g b c e := by
  refine ivp_step tank little (fun u hu => ?_)
  have p := box_part (y := fun u => difZ c u 1 - b.2 • ham g (c u)) hu
    ((s.and lift).mono fun h => (smooth_dif h.1 1).liftsOn.sub (.smul (.const _) h.2)) q d
  refine CBound.trans (.of_le ?_) (plus_cost init p)
  rainof [s, hu.fell]
  intro _ a k
  rw [residual_units a _ _ _ k]

end

variable {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {f : [Drop] → Background K} {b : [Drop] → Data}

namespace Trip

variable [GenericTheory] [ArcTheory] [ElemTheory]

variable (p : Trip m s E g z t)
include p

theorem plane_flex :
    Flex (.atPt (z, t)) 1 (fun a => (jetPlane s g a.1 a.2).1) := by
  apply Flex.of_pt
  rainof [p.charts]
  intro _ c
  obtain ⟨r, h⟩ := c.plane_smooth.fst
  exact ⟨r, h.hol (z, t) ⟨1, stop, by simp⟩⟩

theorem trial_residual (cf : Climate m s E f) :
    size (ham f (jetPlane s g z t) - jetTangent s g z t) ≲ᶜ
      m^1998 * levy m s g z t 1 := by
  let k := cf.port p.plane_band
  have a : Trails (.atPt (z, t)) (T z.1) m s E g f (fun a => a.1) (fun a => a.2)
      (fun a => jetPlane s g a.1 a.2) (m^1998) :=
    ⟨p.pilot 0, clock_tame (w := .atPt z) p.time 0, p.plane_flex.paid0 k rfl,
      by simp only [sub_self]; exact Tiny.zero⟩
  have l : m^1998 ≲ᶜ mist m (jetPlane s g z t).1 := by cost [p.pos]
  have h := (a.residual (p.plane_flex.fee0 k rfl) l).bound
  exact h.trans (p.levy_mist p.plane_gap)

theorem trial_residual_polar (h : Fell (0.09 ≤ |(jetPlane s g z t).1 3|)) :
    size (ham g (jetPlane s g z t) - jetTangent s g z t) ≲ᶜ s^2 := by
  let k := p.port p.plane_band
  have a : Trails (.atPt (z, t)) (T z.1) m s E g g (fun a => a.1) (fun a => a.2)
      (fun a => jetPlane s g a.1 a.2) (s^2) :=
    ⟨p.pilot 0, clock_tame (w := .atPt z) p.time 0, p.plane_flex.paid_polar k (Nat.zero_le _) h,
      by simp only [sub_self]; exact Tiny.zero⟩
  have v := (a.residual (p.plane_flex.fee_polar k (Nat.zero_le _) h) (.refl _)).bound
  exact v

theorem plane_ham_lift [TransferTheory] [FilterTheory] (cf : Climate m s E f) :
    Fell (LiftsOn (fun u => ham f (pathTrial s g z t u)) U) := by
  have h : Fell (∀ u ∈ U, (pathTrial s g z t u).1 ∈ band) := by
    drip u hu; exact (p.part hu).plane_band
  rainof [cf.medium, p.trial_walk, h]
  intro _ d c a
  exact (d.ham_smooth c (KModel.compactZ_Icc ..) (fun _ hu => a _ hu)).liftsOn

end Trip

/-- The actual trajectory may be launched, even off-cone, near the
reference seed with the metric changed. -/
structure Perturb (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t : HK) (f : [Drop] → Background K) (b : [Drop] → Data) : Prop
    extends Trip m s E g z t where
  cf : Climate m s E f
  offset : size (b - (z, t)) ≲ᶜ m^2000

variable [GenericTheory]

theorem Trip.actual (p : Trip m s E g z t) : Perturb m s E g z t g (z, t) :=
  ⟨p, p.toClimate, by simp only [sub_self, Cart.size_zero]; cost []⟩

namespace Perturb

variable (p : Perturb m s E g z t f b)
include p

theorem offsets : size (b.1 - z) ≲ᶜ m^2000 ∧ b.2 - t ≲ᶜ m^2000 := by
  change size (b.1 - (z, t).1) ≲ᶜ m^2000 ∧ b.2 - (z, t).2 ≲ᶜ m^2000
  cost +size [p.offset]

theorem horizon : Fell (|b.2| ≤ |t| + 1) := by
  have h : Fell (|b.2 - t| ≤ 1) := by cost [p.offsets.2, p.m0]
  rainof [h]
  intro _ k
  simpa [add_comm] using (abs_add_le (b.2 - t) t).trans (add_le_add k le_rfl)

theorem subtrip {u : HK} (hu : Moment u) :
    Perturb m s E g z (t * u) f (b.1, b.2 * u) := by
  refine ⟨p.part hu, p.cf, ?_⟩
  simp only [Prod.mk_sub_mk, ← sub_mul]
  cost +size [p.offsets, hu.info]

variable [ArcTheory] [ElemTheory]

theorem launch_base :
    size (pathTrial s g z t 0 - b.1) ≲ᶜ m^1998 := by
  have a : size (z - jetPlane s g z 0) ≲ᶜ m^1998 := p.launch.origin.bound
  simp only [pathTrial, mul_zero]
  cost [swap_size (jetPlane s g z 0) b.1, via b.1 z (jetPlane s g z 0),
    a, p.offsets.1, p.m0, show Fell (0 ≤ size (jetPlane s g z 0 - b.1)) from
      .of_forall (Cart.size_nonneg _)]

variable {r : HK}

omit [ArcTheory] [ElemTheory] in
theorem center_tank (k : Charter m s E g z t r)
    {c : [Drop] → K → Phase K} (hc : Fell (Center s g z t r c)) :
    Fell (Tank units (K.real k.B) r k.L f c b.2) := by
  rainof [k.license, p.cf.profile, hc, p.horizon]
  exact fun l => l.thru _ _ _

theorem plane_tank (k : Charter m s E g z t r) :
    Fell (Tank units (K.real k.B) r k.L f (pathTrial s g z t) b.2) :=
  p.center_tank k ((p.trial_walk.and k.license).mono fun h => center_trial h.1 h.2.pos)

theorem rate {u : HK} (hu : Moment u) :
    size (difZ (pathTrial s g z t) u 1 - b.2 • ham f (jetPlane s g z (t * u))) ≲ᶜ
      m^1998 * levy m s g z (t * u) t := by
  let v : [Drop] → Phase K := ham f (jetPlane s g z (t * u))
  let j : [Drop] → Phase K := jetTangent s g z (t * u)
  let q := p.part hu
  have a : size (v - j) ≲ᶜ m^1998 * levy m s g z (t * u) 1 := q.trial_residual p.cf
  have y : size j ≲ᶜ 1 := q.tangent_cost
  have h : size v ≲ᶜ 1 := by cost +size [a, y, q.levy_one, p.m0]
  apply cost_eq (u := -t • (v - j) + -(b.2 - t) • v)
  · cost +size [a, h, p.offsets.2, p.m0, q.levy_act p.time]
  · have d : Fell (difZ (pathTrial s g z t) u 1 = t • j) := p.trial_dif hu
    rainof [d]
    intro _ d
    change _ = _ - b.2 • v
    rw [d]; kmodule K

variable [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem guided : Guided f b (pathTrial s g z t) (m^1998) :=
  ivp (p.plane_tank p.charter) (by cost [p.s0]) p.trial_walk
    (p.plane_ham_lift p.cf) p.launch_base
    ((p.bill.scale (b := m^1998) (by cost [p.pos])).mono (by cost []))
    (fun _ => p.rate)

theorem endpoint_cost : size (endpoint f b - jetPlane s g z t) ≲ᶜ m^1998 := by
  simpa only [track, pathTrial, mul_one, endpoint] using p.guided.close evening

theorem endpoint_dx :
    size ((endpoint f b).1 - (jetPlane s g z t).1) ≲ᶜ m^1998 := by
  cost +size [p.endpoint_cost]

theorem there : Port m s E f (endpoint f b).1 :=
  p.cf.port (p.near_band (by cost [p.endpoint_dx, p.m0]))

theorem track_center (hr : m^1998 ≺ᶜ r) (pr : Fell (0 < r)) :
    Fell (Center s g z t r (track f b.1 b.2)) := by
  rainmk
  · exact p.guided.reach.mono fun h => h.trackFlow.lifts
  · drip u hu
    cost [p.guided.close hu, hr, pr]

theorem funded (k : Charter m s E g z t r) (hr : m^1998 ≺ᶜ r) :
    Fell (Fund units k.B r k.L f b.1 b.2) := by
  rainmk
  · exact p.guided.reach
  · exact p.center_tank k (p.track_center hr (k.license.mono LicenseTank.pos))
  · exact k.license.mono LicenseTank.total

theorem fueled {C : HK} (q : Plenty C) (k : Charter m s E g z t r) (hr : m^1998 ≺ᶜ r) :
    Fell (Fuel f b.1 b.2 C r) := by
  have l : Fell (K.real k.B ≤ C) := by cost [real_cost k.B, q.info]
  rainof [p.funded k hr, l]
  exact Fund.fuel

theorem safe :
    Fell (∃ h, Safe h units f b.1 b.2) :=
  (p.funded p.charter (by cost [p.s0])).mono Fund.safe

end Perturb

variable [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]
    [SolveTheory] [Theory]

namespace Trip

variable (p : Trip m s E g z t)
include p

theorem safe : Fell (∃ h, Safe h units g z t) := p.actual.safe

theorem phase : size (sail g z t - jetPlane s g z t) ≲ᶜ m^1998 :=
  p.actual.endpoint_cost

theorem dx : size ((sail g z t).1 - (jetPlane s g z t).1) ≲ᶜ m^1998 :=
  p.actual.endpoint_dx

theorem there : Port m s E g (sail g z t).1 := p.actual.there

theorem reach : Fell (Reaches g z t) := p.actual.guided.reach

theorem actual_gap : CSame (cup m (sail g z t).1) (gap m s g z t) :=
  p.gap_near p.dx

theorem fuel {C : HK} (q : Plenty C) :
    Fell (Fuel g z t C (1e-5 * s)) := p.actual.fueled q p.charter (by cost [p.s0])

end Trip

/-! ## Away from equator, the estimates are sharper -/

structure HighTrip (m s E : HK) (g : [Drop] → Background K) (z : [Drop] → Phase K)
    (t : HK) : Prop extends Trip m s E g z t where
  run : Fell (polarRun g z t)

namespace HighTrip

variable (p : HighTrip m s E g z t)
include p

section

omit [GenericTheory] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]
  [IntegrationTheory] [SolveTheory] [Theory]

theorem end_high : Fell (0.1 ≤ |(sail g z t).1 3|) :=
  p.run.mono fun h => h t right_mem_uIcc

theorem subtrip {u : HK} (hu : Moment u) : HighTrip m s E g z (t * u) :=
  ⟨p.part hu, (p.run.and hu.fell).mono fun h _ hv =>
    h.1 _ (uIcc_subset_uIcc_left (part t h.2) hv)⟩

theorem start_high : Fell (0.09 ≤ |z.1 3|) := by
  rainof [p.run]
  intro _ h
  have q := h 0 left_mem_uIcc
  rw [sail_zero] at q
  exact le_trans (by norm_num) q

theorem high : Fell (0.09 ≤ |(sail g z t).1 3|) := by cost! [p.end_high]

end

theorem plane_high : Fell (0.095 ≤ |(jetPlane s g z t).1 3|) := by
  have h : Fell (|(sail g z t).1 3 - (jetPlane s g z t).1 3| ≤
      size ((sail g z t).1 - (jetPlane s g z t).1)) := .of_forall (top_lip ..)
  have d : Fell (|(sail g z t).1 3 - (jetPlane s g z t).1 3| ≤ 0.001) := by
    cost [p.dx, p.m0, h]
  rainof [d, p.end_high]
  intro _ d h
  linarith only [d, h, (abs_sub_abs_le_abs_sub ((sail g z t).1 3) ((jetPlane s g z t).1 3))]

theorem fuel_large {C : HK} (q : Plenty C) :
    Fell (Fuel g z t C 1e-5) := by
  refine p.actual.fueled q (Classical.choice (p.has_charter ?_)) (by cost [p.m0])
  intro u hu
  exact (p.subtrip hu).plane_high.mono fun h => ⟨by norm_num, le_rfl, .inr h⟩

theorem sharp : size (sail g z t - jetPlane s g z t) ≲ᶜ s^2 := by
  suffices h : Guided g (z, t) (pathTrial s g z t) (s^2) by
    simpa only [track, pathTrial, mul_one] using h.close evening
  refine ivp (p.actual.plane_tank p.charter) (by cost [p.s0]) p.trial_walk
    (p.plane_ham_lift p.toClimate) ?_ (.const (by cost [])) ?_
  · simp only [pathTrial, mul_zero]
    have k : size (z - jetPlane s g z 0) ≲ᶜ s^2 := (p.polar_launch p.start_high).origin.bound
    cost [k, swap_size z (jetPlane s g z 0)]
  intro u hu
  let v : [Drop] → Phase K := ham g (jetPlane s g z (t * u))
  let j : [Drop] → Phase K := jetTangent s g z (t * u)
  have q := p.subtrip hu
  have k : size (v - j) ≲ᶜ s^2 := q.trial_residual_polar (by cost! [q.plane_high])
  apply cost_eq (u := -t • (v - j))
  · simp only [Cart.size_smul]
    cost [p.time, k]
  · have d : Fell (difZ (pathTrial s g z t) u 1 = t • j) := p.trial_dif hu
    rainof [d]
    intro _ d
    change _ = _ - t • v
    rw [d]; kmodule K

end HighTrip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
