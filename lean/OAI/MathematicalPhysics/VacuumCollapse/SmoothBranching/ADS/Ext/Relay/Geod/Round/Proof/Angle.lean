module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.Box

/-!
# Screen columns and assembly

Completes the round approximation: `provide` proves `RoundTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped ZoomCalc.KRing

open Ultra Set ZoomCalc DSL AxK ZoomCalc.Cloud
open ZoomCalc.Cart (size)
open scoped Matrix ZoomCalc.Fast.Table ZoomCalc.Fast

set_option genSizeOf false
set_option genInjectivity false

/-! ## Round Jacobi comparison

Compare in first-order form. Keep momentum as second component,
to use coefficient estimates from `Box` (no time derivative
of the cross coefficient needed). As with first variation,
Gronwall the gap then recover a good bound on its position
derivative.
-/

section
open scoped ZoomCalc.ZDiff

variable [Zoom]

def wave (a b : Vec2 K) (t : K) : State :=
  (osc a b t, osc b (switch *ᵥ a) t)

variable (a b : Vec2 K) {t : K}

theorem osc_zero : osc a b 0 = a := by
  ext i; fin_cases i <;> norm_num [osc, cosh, sinh, K.exp_zero]

theorem wave_zero : wave a b 0 = (a, b) := by rw [wave, osc_zero, osc_zero]

variable [ElemTheory]

theorem osc_dif (p : ExpOK t ∧ ExpOK (-t)) :
    HasDifZ (osc a b) t 1 (osc b (switch *ᵥ a) t) := by
  unfold osc cosh sinh
  zdiff
  · ext i; fin_cases i <;> simp [switch, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> kring +merge
  · exact p.1
  · exact p.2

theorem wave_dif (p : ExpOK t ∧ ExpOK (-t)) :
    HasDifZ (wave a b) t 1 ((wave a b t).2, switch *ᵥ (wave a b t).1) := by
  refine (osc_dif a b p).pair ?_
  have e : switch *ᵥ (wave a b t).1 = osc (switch *ᵥ a) (switch *ᵥ b) t := by
    ext i; fin_cases i <;> simp [wave, osc, Matrix.mulVec, dotProduct, Fin.sum_univ_two, switch]
    exact add_comm _ _
  rw [e]
  exact osc_dif _ _ p

theorem smooth_osc [GenericTheory] [ArcTheory] (p : ∀ u ∈ span t, ExpOK u ∧ ExpOK (-u)) :
    SmoothZ (osc a b) (span t) := by
  have k := compact_span t
  have e := SmoothZ.id'.exp k fun u h => (p u h).1
  have n := SmoothZ.id'.neg.exp k fun u h => (p u h).2
  refine SmoothZ.pi fun i => ?_
  fin_cases i
  · exact ((SmoothZ.const _).mul (smooth_divc (e.add n) _)).add
      ((SmoothZ.const _).mul (smooth_divc (e.sub n) _))
  · exact ((SmoothZ.const _).mul (SmoothZ.id'.cos k)).add
      ((SmoothZ.const _).mul (SmoothZ.id'.sin k))

end

section

variable [Zoom]

def guidewave (x : K → Vec2 K) : K → State :=
  wave (x 0) (difZ x 0 1)

def amplitude (x : K → Vec2 K) : K :=
  max (size (x 0)) (size (difZ x 0 1))

def gapstate (o : Screen) (x : K → Vec2 K) (t : K) : State :=
  o.state x t - guidewave x t

structure Line (o : Screen) (x : K → Vec2 K) (t : K) : Prop where
  column (u) : u ∈ span t → o.Column u x
  solved : SolvesZ o.jacField (o.state x) (span t)

variable {s : K} {g : Background K} {z : Phase K} {t lam : K} {o : Screen}

theorem Boxed.time_range (k : Boxed s g z lam o) : MapsTo o.time (span t) (span (o.time t)) := by
  rw [k.time, span_eq t, span_eq]
  rintro _ ⟨u, h, rfl⟩
  exact ⟨u, h, by dsimp; kring +merge⟩

theorem ready_through [Theory] {a : Shaft} {h : ℝ} {w : Scale}
    (q : a.Ready h w t) {u} (hu : u ∈ span t) : a.Ready h w u := by
  rw [span_eq] at hu
  obtain ⟨_, e, rfl⟩ := hu
  exact ⟨q.guide.subtime e, q.fringe, q.axes⟩

theorem lines_through [Theory] [ScreenTheory] (k : Boxed s g z lam o)
    (c : o.carries (span t)) {h : ℝ} {w : Scale} (q : o.Ready h w (o.time t)) :
    Line o o.xu t ∧ Line o o.xn t ∧ Line o o.xv t :=
  let f := fun u (hu : u ∈ span t) => (c.1 u hu).facts (ready_through q (k.time_range hu))
  let r := c.solved q k.time_range
  ⟨⟨fun u h => (f u h).u, r.u⟩, ⟨fun u h => (f u h).n, r.n⟩, ⟨fun u h => (f u h).v, r.v⟩⟩

variable {x : K → Vec2 K}

theorem state_hol (p : o.Column t x) : HolAt (o.state x) t :=
  p.hol_x.pair p.hol_y

theorem Line.state (p : Line o x t) : Leg (o.state x) (span t) :=
  ⟨fun u h => state_hol (p.column u h), p.solved.lifts,
    p.solved.lifts_rhs.congr fun u h => (p.column u h).ode.symm⟩

variable [ArcTheory]

theorem Leg.diff {y z : K → State} {I : Set K} (h : Leg y I) (k : Leg z I) :
    Leg (fun u => y u - z u) I :=
  ⟨fun u b => (h.hol u b).sub (k.hol u b), h.lifts.sub k.lifts,
    (h.lifts_dif.sub k.lifts_dif).congr fun u b =>
      ((h.hol u b).difZ_sub (k.hol u b) _).symm⟩

theorem guide_leg [GenericTheory] [ElemTheory] [TransferTheory] [FilterTheory]
    (e : ∀ u ∈ span t, ExpOK u ∧ ExpOK (-u)) :
    Leg (guidewave x) (span t) :=
  leg_of ((smooth_osc _ _ e).pair (smooth_osc _ _ e))

theorem gap_rate [ElemTheory] (c : o.Column t x) (e : ExpOK t ∧ ExpOK (-t)) :
    let v := difZ (gapstate o x) t 1
    let y := gapstate o x t
    let a := o.state x t
    v.1 = ((o.A t)⁻¹ - 1) *ᵥ a.2 + y.2 - (o.A t)⁻¹ *ᵥ (o.D t *ᵥ a.1) ∧
    v.2 = (o.D t)ᵀ *ᵥ (v.1 + (guidewave x t).2) +
      (o.R t - switch) *ᵥ a.1 + switch *ᵥ y.1 := by
  have a := (state_hol c).hasDifZ 1
  rw [c.ode] at a
  dsimp only; unfold gapstate guidewave
  rw [(a.sub (wave_dif _ _ e)).difZ]
  simp only [Screen.jacField, jacField, Prod.fst_sub, Prod.snd_sub, sub_add_cancel,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  constructor <;> abel

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {r lam : HK} {o : [Drop] → Screen} {x : [Drop] → K → Vec2 K}

theorem switch_size [GenericTheory] : size switch ≲ᶜ 1 := by
  unfold switch
  cost +size []

theorem osc_bound [GenericTheory] [ArcTheory] [ElemTheory] {a b : [Drop] → Vec2 K}
    (p : t ≲ᶜ 1) (h : size a ≲ᶜ r) (k : size b ≲ᶜ r) :
    size (osc a b t) ≲ᶜ r := by
  let v := Like.constK (w := pulse t 0) (r := 1) t p
  have u : K.cos t ≲ᶜ 1 := v.trig.1.fstT.val
  have v₁ : K.sin t ≲ᶜ 1 := v.trig.2.fstT.val
  have u' : cosh t ≲ᶜ 1 := v.coshZ.fstT.val
  have v' : sinh t ≲ᶜ 1 := v.sinhZ.fstT.val
  unfold osc
  cost +size [u, v₁, u', v', h, k]

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

local notation "a₀" => amplitude x
local notation "y" => gapstate o x

omit [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory] in
theorem guide_size (p : t ≲ᶜ 1) : size (guidewave x t) ≲ᶜ a₀ := by
  have u : size (x 0) ≲ᶜ a₀ := by unfold amplitude; cost +size []
  have v : size (difZ x 0 1) ≲ᶜ a₀ := by unfold amplitude; cost +size []
  have w : size (switch *ᵥ x 0) ≲ᶜ a₀ := by cost +size [u, switch_size]
  unfold guidewave wave
  cost +size [osc_bound p u v, osc_bound p v w]

theorem gap_start (p : Print m s E g z 0 r) (k : Fell (Boxed s g z lam o)) :
    size (y 0) ≲ᶜ r * a₀ := by
  have e : Fell (y 0 = (0, (o.A 0 - 1) *ᵥ difZ x 0 1 + o.D 0 *ᵥ x 0)) :=
    .of_forall (by
      intro
      rw [gapstate, Screen.state, Screen.y, guidewave, wave_zero, Prod.mk_sub_mk, sub_self,
        Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_right_comm])
  have m : size (o.A 0 - 1) ≲ᶜ r := (p.metric k).diff.bound
  refine cost_eq ?_ (e.mono fun a => a.symm)
  unfold amplitude
  cost +size [m, p.cross_cost k]

theorem gap_cost (p : Print m s E g z t r) (k : Fell (Boxed s g z lam o))
    (c : Fell (o.Column t x)) :
    size (difZ y t 1).1 ≲ᶜ size (y t) + |r * a₀| ∧
    size (difZ y t 1) ≲ᶜ (size (y t) + |r * a₀|) * levy m s g z t 1 := by
  obtain ⟨i, j⟩ := fell_and.mp ((c.and p.exp).mono fun a => gap_rate a.1 a.2)
  have d := p.cross_cost k
  have inv : size (o.A t)⁻¹ ≲ᶜ 1 := by cost +size [p.inverse k, p.still.sm]
  have g₀ := guide_size (x := x) p.time
  have v : size (o.state x t) ≲ᶜ size (y t) + |a₀| := by
    unfold gapstate; cost +size [g₀]
  have low : size (difZ y t 1).1 ≲ᶜ size (y t) + |r * a₀| := by
    refine cost_eq ?_ (i.mono fun a => a.symm)
    cost +size [p.inverse k, p.still.sm, v, d, inv]
  have high : size (difZ y t 1).2 ≲ᶜ (size (y t) + |r * a₀|) * levy m s g z t 1 := by
    refine cost_eq ?_ (j.mono fun a => a.symm)
    cost +size [low, g₀, v, d, p.curvature k, p.still.sm, p.levy_one, switch_size]
  refine ⟨low, ?_⟩
  change size ((difZ y t 1).1, (difZ y t 1).2) ≲ᶜ _
  cost +size [low, high, p.levy_one]

theorem follows_of (k : Fell (Boxed s g z lam o))
    (path : ∀ u : HK, Moment u → Print m s E g z (t * u) r)
    {b : HK} (costs : Tiny.Covers b r) (h : Fell (Line o x t)) :
    Fell (follows t b x) := by
  have p : Print m s E g z t r := by simpa only [mul_one] using path 1 evening
  have p₀ : Print m s E g z 0 r := by simpa only [mul_zero] using path 0 morning
  have e : Fell (∀ v ∈ span t, ExpOK v ∧ ExpOK (-v)) := by
    simp only [span_eq, forall_mem_image]
    drip u hu; exact (path u hu).exp
  have leg : Fell (Leg y (span t)) :=
    (h.and e).mono fun a => a.1.state.diff (guide_leg a.2)
  have v : size (y t) ≲ᶜ r * a₀ :=
    p.grow leg (gap_start p₀ k) fun u hu =>
      (gap_cost (path u hu) k ((h.and hu.fell).mono fun a => a.1.column _ (part _ a.2))).2
  have l := (gap_cost p k (h.mono fun a => a.column _ right_mem_uIcc)).1
  have n : Fell (0 ≤ a₀) := .of_forall (le_max_of_le_left (Cart.size_nonneg _))
  change Fell (C1 (fun u => (y u).1) t (b * a₀))
  have a : Fell (size (y t).1 ≤ b * a₀) := by cost +size [v, n, costs.1, costs.2]
  have d : Fell (size (difZ y t 1).1 ≤ b * a₀) := by cost +size [l, v, n, costs.1, costs.2]
  rainof [leg, a, d]
  exact fun q v d => ⟨v, by rw [((q.hol _ right_mem_uIcc).hasDifZ _).fst.difZ]; exact d⟩

end

/-!
## Initial bounds

A Gram derivative entry controls one contraction against the unknown
column velocity; torque symmetry controls the other.
-/

section

variable [Zoom]

open ZoomCalc.BigZ

theorem two_abs {x y z w a b : K} (p : |x| ≤ a) (q : |y| ≤ b)
    (r : |z| ≤ a) (s : |w| ≤ b) : |x * y - z * w| ≤ 2 * (a * b) := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  have h := (abs_nonneg _).trans p
  exact add_le_add (mul_le_mul p q (abs_nonneg _) h) (mul_le_mul r s (abs_nonneg _) h)

theorem cramer [GenericTheory] {D : K} (d : 1 ≤ D) {u v p : Vec2 K}
    (a : size u ≤ D) (b : size v ≤ D)
    (c : |u ⬝ᵥ p| ≤ 20 * D^2) (e : |v ⬝ᵥ p| ≤ D) :
    size ((cols u v).det • p) ≤ 40 * D^3 ∧ |(cols u v).det| ≤ 2 * D^2 := by
  have id : (cols u v).det • p =
      ![v 1 * (u ⬝ᵥ p) - u 1 * (v ⬝ᵥ p), u 0 * (v ⬝ᵥ p) - v 0 * (u ⬝ᵥ p)] := by
    ext i; fin_cases i <;> simp [cols, Matrix.det_fin_two, dotProduct, Fin.sum_univ_two] <;>
      kring +merge
  have hu := size_vector_le_iff.mp a
  have hv := size_vector_le_iff.mp b
  have e' := e.trans (show D ≤ 20 * D^2 by nlinarith only [d])
  constructor
  · rw [id, size_vector_le_iff, show 40 * D^3 = 2 * (D * (20 * D^2)) by kring]
    intro i; fin_cases i
    · exact two_abs (hv _) c (hu _) e'
    · exact two_abs (hu _) e' (hv _) c
  · rw [Matrix.det_fin_two, sq]
    exact two_abs (hu _) (hv _) (hv _) (hu _)

variable {o : Screen}

/-- Mild hypotheses on screen coefficients at launch. -/
structure Moderate (o : Screen) : Prop where
  base : size (o.A 0) ≤ 2
  inv : size (o.A 0)⁻¹ ≤ 2
  cross : size (o.D 0) ≤ 1
  rate : size (difZ o.A 0 1) ≤ 1

def extra (o : Screen) (x : K → Vec2 K) :=
  o.D 0 *ᵥ x 0 +
    (2⁻¹ : K) • ((difZ o.A 0 1 - o.D 0 - (o.D 0)ᵀ) *ᵥ x 0)

theorem cov_write (o : Screen) (x : K → Vec2 K) :
    o.cov x 0 = o.A 0 *ᵥ difZ x 0 1 + extra o x := add_assoc ..

section

variable [GenericTheory]

theorem Moderate.err (m : Moderate o) {x : K → Vec2 K} {D : K} (h : size (x 0) ≤ D) :
    size (extra o x) ≤ 5 * D := by
  have a : size (difZ o.A 0 1 - o.D 0 - (o.D 0)ᵀ) ≤ 1 + 1 + 1 :=
    (size_sub_le ..).trans (add_le_add
      ((size_sub_le ..).trans (add_le_add m.rate m.cross))
      ((size_transpose _).trans_le m.cross))
  refine (Cart.size_add_le ..).trans ?_
  rw [Cart.size_smul, abs_of_pos (by norm_num : (0 : K) < 2⁻¹)]
  refine (add_le_add (size_mulVec_le_of_le m.cross h)
    (mul_le_mul_of_nonneg_left (size_mulVec_le_of_le a h) (by norm_num))).trans ?_
  refine le_of_eq ?_
  rw [Fintype.card_fin]
  kring

theorem Moderate.initial (m : Moderate o) (a : (o.A 0).det ≠ 0)
    {D : K} (d : 1 ≤ D)
    (hu : size (o.xu 0) ≤ D) (hu' : size (difZ o.xu 0 1) ≤ D) (hv : size (o.xv 0) ≤ D)
    (diag : |o.xv 0 ⬝ᵥ o.cov o.xv 0| ≤ D)
    (symm : o.xu 0 ⬝ᵥ o.cov o.xv 0 = o.xv 0 ⬝ᵥ o.cov o.xu 0) :
    |(o.leaf 0).det| * size (difZ o.xv 0 1) ≤ 1000 * D^3 := by
  have d0 : 0 ≤ D := zero_le_one.trans d
  have u : size (o.cov o.xu 0) ≤ 9 * D := by
    rw [cov_write]
    refine (Cart.size_add_le ..).trans
      ((add_le_add (size_mulVec_le_of_le m.base hu') (m.err hu)).trans ?_)
    rw [Fintype.card_fin]; exact le_of_eq (by kring)
  have c : |o.xu 0 ⬝ᵥ o.cov o.xv 0| ≤ 20 * D^2 := by
    rw [symm]
    refine (abs_dotProduct_le_of_le hv u).trans ?_
    rw [Fintype.card_fin]
    norm_num; nlinarith only [sq_nonneg D]
  obtain ⟨p, q⟩ := cramer d hu hv c diag
  let z := (o.leaf 0).det
  have e : size (z • extra o o.xv) ≤ 10 * D^3 := by
    rw [Cart.size_smul]
    refine (mul_le_mul q (m.err hv) (Cart.size_nonneg _) (by positivity)).trans ?_
    exact le_of_eq (by kring)
  rw [← Cart.size_smul]
  have v := size_mulVec_le_of_le m.inv ((size_sub_le ..).trans (add_le_add p e))
  change size ((o.A 0)⁻¹ *ᵥ (z • _ - z • _)) ≤ _ at v
  rw [← smul_sub, cov_write, add_sub_cancel_right, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a), Matrix.one_mulVec, Fintype.card_fin] at v
  refine v.trans ?_
  norm_num; linarith only [pow_nonneg d0 3]

end

variable [Theory] [ArcTheory] [GenericTheory] [ScreenTheory]

theorem Boxed.init {s : K} {g : Background K} {z : Phase K} {lam : K}
    (k : Boxed s g z lam o) (m : Moderate o) (p : o.Placed 0)
    {h : ℝ} {w : Scale} (r : o.Ready h w (o.time 0))
    (D : K) (d : 1 ≤ D)
    (hu : size (o.xu 0) ≤ D) (hu' : size (difZ o.xu 0 1) ≤ D) (hv : size (o.xv 0) ≤ D)
    (gram : |o.time 1 * difZ o.G 0 1 1 1| ≤ D) :
    |(o.leaf 0).det| * size (difZ o.xv 0 1) ≤ 1000 * D^3 := by
  have torque := p.torque r
  have hol := r.frame.hol_gram
  have vel : HasDifZ o.time 0 1 (o.time 1 • (1 : K)) := by
    simpa only [smul_eq_mul, mul_one, k.time] using k.roll 0
  have rate := ((vel.comp hol).const_smul ((1 : K) / 9)).difZ
  have zero : o.time 0 = 0 := by simp [k.time]
  rw [hol.difZ_dir_smul, zero] at rate
  have ref := torque.dif
  unfold Screen.weightedGram at ref
  rw [k.weight, rate] at ref
  refine m.initial p.det d hu hu' hv ?_ ?_
  · have t := congrArg (fun A : Mat2 K => A 1 1) ref
    simp [Matrix.mul_apply, Screen.leaf, Screen.momenta, cols, Fin.sum_univ_two] at t
    rw [dotProduct, Fin.sum_univ_two, abs_le]
    obtain ⟨a, b⟩ := abs_le.mp gram
    constructor <;> linarith only [a, b, t]
  · simpa [Matrix.mul_apply, Screen.leaf, Screen.momenta, cols, dotProduct, Fin.sum_univ_two] using
      torque.symmetric.apply 1 0

end

section

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}
    {r lam b : HK} {o : [Drop] → Screen}
    {h : [Drop] → ℝ} {w : [Drop] → Scale}

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory]

theorem Print.moderate (p : Print m s E g z 0 r) (k : Fell (Boxed s g z lam o)) :
    Fell (Moderate o) := by
  have base : size (o.A 0 - 1) ≲ᶜ r := (p.metric k).diff.bound
  rainmk
  · cost! +size [base, p.still.sm]
  · cost! +size [p.inverse k, p.still.sm]
  · cost [p.cross_cost k, p.still.sm]
  · cost [p.rate k, p.still.sm]

variable [ScreenTheory]

theorem angle
    (path : ∀ u : HK, Moment u → Print m s E g z (t * u) r)
    (costs : Tiny.Covers b r)
    (k : Fell (Boxed s g z lam o))
    (ready : Fell (o.Ready h w (o.time t))) :
    Fell (Angle s g o z t b) := by
  have p : Print m s E g z t r := by simpa only [mul_one] using path 1 evening
  have p₀ : Print m s E g z 0 r := by simpa only [mul_zero] using path 0 morning
  have c := p.carries k
  have v := p.printed_near k ready
  obtain ⟨lu, ln, lv⟩ : Fell (Line o o.xu t) ∧ Fell (Line o o.xn t) ∧ Fell (Line o o.xv t) := by
    simp only [← fell_and]
    rainof [k, c, ready]
    exact fun k c r => lines_through k c r
  rainmk
  · exact c
  · exact v.mono fun e => e.mono fun _ a => a.1
  · exact v.mono fun e => e.mono fun _ a => a.2
  · exact (p.metric k).diff.hit costs
  · cost [p.rate k, costs.1, costs.2]
  · cost [p.cross_cost k, costs.1, costs.2]
  · exact follows_of k path costs lu
  · exact follows_of k path costs ln
  · exact follows_of k path costs lv
  · rainof [k, p₀.moderate k, p₀.placed k, ready]
    exact fun e m p d => e.init m p (ready_through d (e.time_range left_mem_uIcc))

end

/-! ## The offer -/

section

local instance [Zoom] : Nonempty Shaft :=
  ⟨⟨⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0⟩, 0, 0, 0⟩⟩

local instance [Zoom] : Nonempty Scale := ⟨⟨0, 0⟩⟩

variable [Overcast] {m s E : HK} {g : [Drop] → Background K}
    {z : [Drop] → Phase K} {t : HK}

theorem Climate.trip (p : Climate m s E g) (a : Fell (Seed s g z)) (k : Fell (|t| ≤ 4)) :
    Trip m s E g z t :=
  ⟨⟨p, a⟩, by cost [k]⟩

theorem Climate.short [GenericTheory] (p : Climate m s E g)
    (a : Fell (Seed s g z)) (k : Fell (|t| ≤ 4))
    {b : [Drop] → Data} (d : Fell (size (b - (z, t)) ≤ m^2000)) :
    Perturb m s E g z t g b :=
  ⟨p.trip a k, p, by cost +size [d]⟩

variable [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory] [ScreenTheory]

theorem service (p : Climate m s E g) {c : HK} (q : Plenty c) : Fell (Service c m s E g) := by
  rainmk
  · drip x b
    exact (p.port b).slate q
  · drip z t a k
    rw [fell_and]
    refine ⟨(p.trip a k).fuel q, ?_⟩
    drip r
    exact HighTrip.fuel_large ⟨p.trip a k, r⟩ q
  · drip z t a k
    exact (p.trip a k).reading q
  · drip z t w D a k v
    exact Motion.response ⟨p.trip a k, v⟩ q
  · drip z t b a k d
    exact (p.short a k d).halo q
  · drip z t f b a e cf small j u k d dist
    obtain ⟨x, y⟩ := (p.short u k d).close ⟨p.small, cf⟩ small dist j
    exact (x.near q y).and (x.second.halo q)
  · drip z t f a e cf small u k j dist
    exact ((p.trip u k).actual.along ⟨p.small, cf⟩ small dist j).traj_le q
  · drip z t lam a h w seed time metric nz align ready
    let x := p.trip seed time
    have b : Fell (Boxed s g z lam (screen s a z lam)) := by
      rainof [metric, nz, align]
      intro _ m l u
      refine ⟨?_, rfl, rfl, rfl, l, u, m⟩
      rw [← m]; rfl
    dsimp only
    rw [fell_and]
    refine ⟨angle (fun _ hu => (x.part hu).draft) (by unfold Tiny.Covers; cost [p.m0]) b ready, ?_⟩
    drip r
    exact angle (fun _ hu => (HighTrip.subtrip ⟨x, r⟩ hu).pure_draft)
      (by unfold Tiny.Covers; cost [p.s0, q.info]) b ready

end

theorem round_offer [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory] [ScreenTheory] :
    ∃ C d, Offer C d := by
  obtain ⟨b, pos, use⟩ := uniform (p := fun d =>
    ∀ m s E g, m ≤ d → Profile m s E g → Service (1 + d⁻¹) m s E g) (by
      intro _ d n l
      drip m s E g a p
      have mp : Fell (0 < m) := p.mono Profile.m_pos
      exact service ⟨by cost [mp, a, n, l], p⟩ ⟨by cost [n, l], by cost [n]⟩)
  refine ⟨1 + b⁻¹, b, le_add_of_nonneg_right (by positivity), pos, ?_⟩
  intro _ m s E g a p
  simpa using use (K.real b) (by simpa using K.real_strictMono pos) le_rfl m s E g a p

theorem provide [GenericTheory] [ArcTheory] [ElemTheory]
  [TransferTheory] [FilterTheory] [IntegrationTheory] [SolveTheory] [Theory] [ScreenTheory] :
    RoundTheory where
  offer := round_offer
  rescale p n := (p.scale n).2
  restart := run_again

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof.provide

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Round.Proof
