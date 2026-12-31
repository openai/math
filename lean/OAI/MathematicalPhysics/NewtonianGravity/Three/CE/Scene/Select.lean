module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene
import OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Bridge
import OAI.MathematicalPhysics.NewtonianGravity.NC.DerivativeAnalytic
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.Two.Final.ArrReg
import OAI.MathematicalPhysics.NewtonianGravity.Three.JobNC
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Selecting the calls

Tune the total longitude (rounded masses and reference spin), including
through bias, by changing chip values for slider calls. We have exact
candidate angle computations independent of any calibration on the linear
parts. We use the derivative w.r.t. one sliding argument, available by
analytic differentiation with the same access. Estimate the increments
even for the finest sliders, relative to the pitch at each.

For each candidate of each call we have two points at the working level,
exactly matched through the raw return for rounded masses. Estimates for
these calls, and their computability.

See `Scene.Dial` for the result at this stage.
-/

noncomputable section

@[expose] public section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

variable {D : Dim}

/-! ## Contacts -/

section
variable (x : Scene D) (y : PrivIndex D) (chip side : Bool)

/-- Crossed argument for matching a candidate. -/
def crossed : Lab.Cross D.d := (x.a y.1, (x.options y chip).wide)

abbrev raw := x.l.raw (x.who y.2)

/-- Sending or receiving point of a candidate. -/
def point : PC D.d := ((x.raw y).loc side y.1.n (x.crossed y chip)).2

abbrev hit : Loc D.d := (x.a y.1, x.point y chip side)

abbrev slot := (x.raw y).link.act side y.1.n

/-- Angle change of call when tracing. -/
def yaw := (x.slot y x.fwd).yaw (x.g y.1) (x.hit y chip x.fwd)

/-- Forward slot reduced derivative at the contact. -/
def jac := fderiv ℝ (x.slot y true).f (x.hit y chip true)

abbrev Valid := x.Here y.1 ∧ y.2 < x.count y.1.n

end

section
variable (x : Scene D) (c : Lab.Call)

theorem loss : Lab.loss x.k c ≤ Lab.para x.k := by
  unfold Lab.loss
  split
  · exact le_rfl
  · cost
end

namespace Valid

variable {x : Scene D} {y : PrivIndex D} (h : x.Valid y) (chip side : Bool)
include h

theorem raw :
    (x.raw y).Bounds x.l.g x.k.b (Lab.loss x.k (x.who y.2))
      (x.l.cross (x.who y.2)) y.1.n := h.1.bounds.raw.raw _

theorem near :
    dist (x.crossed y chip) (x.l.center (x.who y.2)) ≤ P y.1 (-0.9 * x.k.ey) := by
  rw [Prod.dist_eq]
  refine max_le (h.1.dist_a.trans ?_) ((h.1.fits _ h.2).wide chip)
  power_bound h.1.hb; cost

theorem cross : x.crossed y chip ∈ x.l.cross (x.who y.2) := by
  refine (h.near chip).trans (le_trans ?_ h.1.rad)
  power_bound h.1.hb; cost

theorem match_send :
    (x.slot y true).eval (x.hit y chip true) = x.hit y chip false :=
  h.raw.match_eq _ (h.cross chip)

theorem match_slot :
    (x.slot y side).eval (x.hit y chip side) = x.hit y chip (!side) := by
  cases side
  · rw [← h.match_send chip]; exact Arr.eval_inv_eval (x.slot y true) _
  · exact h.match_send chip

theorem radius : x.r y.1 30500 ≤ P y.1 (-Lab.loss x.k (x.who y.2)) :=
  Real.rpow_le_rpow_of_exponent_le h.1.hb.one_lt.le (neg_le_neg (x.loss _))

theorem cost_le : P y.1 (Lab.loss x.k (x.who y.2)) ≤ x.b y.1 30500 :=
  Real.rpow_le_rpow_of_exponent_le h.1.hb.one_lt.le (x.loss _)

theorem reaches :
    closedBall (x.hit y chip side) (x.r y.1 30500) ⊆ (x.raw y).link.dom side y.1.n :=
  fun _ hz => h.raw.reaches side _ (h.cross chip) (closedBall_subset_closedBall h.radius hz)

theorem dom : x.hit y chip side ∈ (x.raw y).link.dom side y.1.n :=
  h.reaches chip side (mem_closedBall_self (by positivity))

theorem point : ‖x.point y chip side‖ ≤ x.b y.1 30500 :=
  (norm_snd_le (x.hit y chip side)).trans ((h.raw.link.small _ _ (h.dom chip side)).trans h.cost_le)

theorem control (z) (hz : z ∈ (x.raw y).link.dom side y.1.n) :
    Controlled (x.g y.1) (x.slot y side) id z (x.r y.1 30500) (x.b y.1 30500) :=
  ((h.raw.link.control side z hz).shrink h.radius).mono h.cost_le

theorem reg :
    (x.slot y side).Reg (x.g y.1) (x.g y.1) (x.hit y chip side) :=
  (h.control side _ (h.dom chip side)).regular _ (mem_ball_self (by positivity))

theorem jac : ‖x.jac y chip‖ ≤ x.b y.1 30400 := by
  refine ((h.control true _ (h.dom chip true)).f_bound.norm_fderiv_le (by positivity)).trans ?_
  power_bound h.1.hb; cost

theorem yaw : x.yaw y chip =
    let v := (x.raw y).yaw x.l.g y.1.n (x.crossed y chip)
    bif x.fwd then v else -v := by
  unfold Scene.yaw
  cases x.fwd
  · rw [← h.match_send chip]
    exact (h.reg chip true).yaw_inv
  · rfl

theorem track :
    closedBall (x.hit y chip x.fwd) (x.r y.1 30500) ⊆
      (x.track y.1).dom (.inr (x.who y.2)) := by
  change _ ⊆ x.l.domain _ _ _
  by_cases e : x.who y.2 = Lab.long
  · have t := ((Layout.who_long ..).mp e).1
    have f : x.fwd = true := by rw [fwd, t]; rfl
    rw [f]; exact h.reaches chip true
  rw [Lab.domain_eq _ _ _ (fun he => e (Sum.inr.inj he))]
  exact h.reaches chip x.fwd

theorem near_point :
    dist ((x.options y chip).point side) (x.point y chip side) ≤ P y.1 (-x.k.hi 29500) := by
  rw [Prod.dist_eq]
  apply max_le
  · exact (dist_self _).le.trans (by positivity)
  have e := (h.1.fits _ h.2).narrow chip
  rw [Prod.dist_eq, max_le_iff] at e
  cases side
  · exact e.2
  · exact e.1

theorem long (e : x.who y.2 = Lab.long) :
    x.hit y chip true ∈ x.l.longDom y.1.n ∧
    2 * P y.1 x.k.ρ ≤ (x.slot y true).clock (x.g y.1) (x.hit y chip true) := by
  have hc := h.cross chip
  change (x.raw y).loc true _ (x.crossed y chip) ∈ _ ∧
    _ ≤ (x.raw y).clock x.l.g y.1.n (x.crossed y chip)
  unfold Scene.raw
  rw [e] at hc ⊢
  exact ⟨⟨_, hc, rfl⟩, h.1.bounds.raw.duration _ hc⟩

theorem short (e : x.who y.2 ≠ Lab.long) :
    |(x.slot y side).clock (x.g y.1) (x.hit y chip side)| ≤ x.b y.1 39000 := by
  have ht := h.raw.link.control side _ (h.dom chip side)
  rw [Lab.loss, ite_eq_right e] at ht
  let z := x.hit y chip side
  have hk : ‖(x.slot y side).K z‖ ≤ x.b y.1 40000 :=
    ht.K_bound.bound _ (mem_ball_self (by positivity))
  have hy : ‖(x.slot y side).yaw (x.g y.1) z‖ ≤ x.b y.1 40000 :=
    ht.yaw_bound.bound _ (mem_ball_self (by positivity))
  rw [Arr.clock]
  power_bound h.1.hb [hk, hy, show ‖z.1.1‖ ≤ x.b y.1 55000 from h.1.j]
  cost

end Valid

/-! ## Computation -/

variable {α : Type} {ctx : Ctx α} {mode : NC.Mode}

theorem parallel_cases
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
    (s : Lab.Call → ℕ → Set X) (f : Lab.Call → ℕ → X → Y)
    (hf : ∀ c, Lab.Parallel (s c) (f c)) (ht : Tendsto ctx.n ctx.l atTop)
    {c} (run : Runs .nc ctx c) :
    RunsROn .nc ctx (fun a => f (c a) (ctx.n a)) (fun a => s (c a) (ctx.n a)) := by
  intro β C p e z hz mem
  apply RunsR.finite_cases (run.lift e)
  intro j
  have ht' := (ht.comp e.tendsto).congr e.n
  refine (hf j (C := C.on {a | c (p a) = j}) (ht'.mono_left inf_le_left) (hz.on _)
    (C.eventually_on.mpr (mem.mono ?_))).congr (C.mem_on.mono ?_)
  · intro a h eq
    change z a ∈ s j (C.n a)
    rw [← e.n, ← show c (p a) = j from eq]
    exact h
  · intro a eq
    change f j (C.n a) (z a) = f (c (p a)) _ _
    rw [show c (p a) = j from eq, e.n]

variable (x : Scene D)

theorem tendsto_J : Tendsto x.J.n x.J.l atTop :=
  x.loop.tends_priv x.S x.k

theorem runs_who : Runs .nc x.J (fun y => x.who y.2) :=
  Layout.runs_who x.u x.idx

theorem runs_crossed (chip) : RunsR .nc x.J (fun y => x.crossed y chip) :=
  (x.runs_a.lift x.extW).pair (x.placements.wide chip)

theorem runs_narrow (chip) :
    RunsR .nc x.J (fun y => (x.raw y).narrow y.1.n (x.crossed y chip)) :=
  (parallel_cases (fun c _ => x.l.cross c) (fun c => (x.l.raw c).narrow)
    (fun c => (x.good.predict.raw c).narrow) x.tendsto_J x.runs_who).apply
      (x.runs_crossed chip) (x.valid.mono fun _ h => Valid.cross h chip)

theorem runs_point (chip side) : RunsR .nc x.J (fun y => x.point y chip side) := by
  cases side
  · exact (x.runs_crossed chip).snd.snd.pair (x.runs_narrow chip).snd
  · exact (x.runs_crossed chip).snd.fst.pair (x.runs_narrow chip).fst

theorem runs_hit (chip side) : RunsR .nc x.J (fun y => x.hit y chip side) :=
  (x.runs_a.lift x.extW).pair (x.runs_point chip side)

theorem slot_parallel (side) :
    RunsROn .nc x.J (fun y => readout (x.g y.1) (x.slot y side))
      (fun y => (x.raw y).link.dom side y.1.n) :=
  parallel_cases (fun c => (x.l.raw c).link.dom side)
    (fun c n => readout (x.l.g n) ((x.l.raw c).link.act side n))
    (fun c => (x.good.predict.raw c).link side) x.tendsto_J x.runs_who

theorem runs_yaw (chip) : RunsR .nc x.J (fun y => x.yaw y chip) :=
  ((x.slot_parallel x.fwd).apply (x.runs_hit chip x.fwd)
    (x.valid.mono fun _ h => Valid.dom h chip x.fwd)).snd.snd

theorem guarded_scale (v : ℝ) : Guarded ctx (fun a => scaleL (ctx.n a) ^ v) :=
  Guarded.of_inv (Eventually.of_forall fun _ => by positivity)
    ((moderate_scaleL (-v)).mono (Eventually.of_forall fun _ =>
      (Real.rpow_neg (by positivity) _).symm.le))

theorem runs_jac (chip) : RunsR .nc x.J (fun y => x.jac y chip) := by
  refine (x.runs_hit chip true).fderiv_analytic
    (s := fun y => (x.raw y).link.dom true y.1.n)
    (f := fun y => (x.slot y true).f)
    ?_ (guarded_scale (-x.k.lo 30500)) (moderate_scaleL (x.k.lo 30500)) ?_
  · intro _ _ _ e _ hz mem
    exact (x.slot_parallel true e hz mem).fst
  refine x.valid.mono fun y (h : x.Valid y) => ?_
  exact ⟨ball_subset_closedBall.trans (h.reaches chip true),
    (h.control true _ (h.dom chip true)).f_bound⟩

/-- Access on a neighborhood of any contact. -/
theorem access_slot
    {y} (e : Ext x.J ctx y) (side) {z} (hz : RunsR mode ctx z)
    (near : ∀ᶠ a in ctx.l, ∃ chip,
      dist (z a) (x.hit (y a) chip side) ≤ x.r (y a).1 30500 / 2) :
    RunsR mode ctx (fun a =>
      readout (x.g (y a).1) (x.slot (y a) side) (z a)) := by
  refine hz.eval_analytic ((x.slot_parallel side).lift e)
    ((guarded_scale (-x.k.lo 30400)).lift e) ((moderate_scaleL (x.k.lo 30500)).lift e) ?_
  refine ((e.tendsto.eventually x.valid).and near).mono ?_
  rintro a ⟨(h : x.Valid (y a)), chip, near⟩
  have lt : x.r (y a).1 30400 ≤ x.r (y a).1 30500 / 2 := by
    power_bound h.1.hb
    · positivity
    · cost
  have sub : ball (z a) (x.r (y a).1 30400) ⊆ (x.raw (y a)).link.dom side (y a).1.n :=
    (ball_subset_ball' (by est [lt, near])).trans
      (ball_subset_closedBall.trans (h.reaches chip side))
  exact ⟨sub, (h.control side _ (sub (mem_ball_self (by positivity)))).bound.shrink
    (lt.trans (half_le_self (by positivity)))⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene
end

/-! ## Estimating the toggle -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene

open Filter Metric NC Two Final
open scoped FastNormed FastCore

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

public theorem remainder_lip
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {r M s : ℝ} {x y z : X}
    (h : ABound r f x M) (hr : 0 < r)
    (hs : s ≤ r / 4) (hy : dist y x ≤ s) (hz : dist z x ≤ s) :
    ‖f y - f z - fderiv ℝ f x (y - z)‖ ≤ 8 * M / r ^ 2 * s * ‖y - z‖ := by
  refine (convex_closedBall x s).norm_image_sub_le_of_norm_fderiv_le' ?_ ?_ hz hy
  · intro a ha
    exact (h.analytic a ((mem_closedBall.mp ha).trans_lt (by est [hs, hr]))).differentiableAt
  intro a ha
  rw [← dist_eq_norm]
  refine ((h.fderiv (half_lt_self hr)).lip (s := r / 4) (by est [hr])
    (closedBall_subset_closedBall hs ha) (mem_closedBall_self (by positivity))).trans ?_
  rw [show M / (r - r / 2) / (r / 2 - r / 4) = 8 * M / r ^ 2 by vector [hr]]
  have hm : 0 ≤ M := (norm_nonneg _).trans (h.bound x (mem_ball_self hr))
  exact mul_le_mul_of_nonneg_left ha (by positivity)

theorem changed
    {f : X → ℝ} {r M s d ε : ℝ} {x y z v : X}
    (h : ABound r f x M) (hr : 0 < r)
    (hs : s ≤ r / 4) (hy : dist y x ≤ s) (hz : dist z x ≤ s)
    (hv : ‖v‖ ≤ 1) (hd : 0 ≤ d) (he : ε ≤ 1)
    (move : dist (y - z) (d • v) ≤ ε * d) :
    |f y - f z - fderiv ℝ f x v * d| ≤ (8 * M / r ^ 2 * s * 2 + M / r * ε) * d := by
  rw [dist_eq_norm] at move
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.bound x (mem_ball_self hr))
  have nonneg : 0 ≤ s := dist_nonneg.trans hy
  have disp : ‖y - z‖ ≤ 2 * d := by
    apply (norm_le_norm_sub_add _ (d • v)).trans
    rw [norm_smul, Real.norm_of_nonneg hd]
    est [move, he, hv, hd]
  rw [add_mul, mul_assoc _ 2, mul_assoc _ ε]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f x (y - z)) _).trans
  refine add_le_add ((remainder_lip h hr hs hy hz).trans
    (mul_le_mul_of_nonneg_left disp (by positivity))) ?_
  rw [mul_comm _ d, ← smul_eq_mul, ← map_smul, ← map_sub]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul (h.norm_fderiv_le hr) move (norm_nonneg _) (by positivity))

end

variable {D : Dim} (x : Scene D)

abbrev sample (p : Priv D) : Lab.Cross D.d :=
  (x.a p, x.l.wides Lab.slider)

def vectorX : Lab.Cross D.d :=
  (0, Pi.single x.l.axis 1, 0)

abbrev angle (n : ℕ) := (x.l.raw Lab.slider).yaw x.l.g n

def rawSlope (p : Priv D) :=
  fderiv ℝ (x.angle p.n) (x.sample p) x.vectorX

def slope (p : Priv D) := bif x.fwd then x.rawSlope p else -x.rawSlope p

theorem abs_slope (p) : |x.slope p| = |x.rawSlope p| := by
  unfold slope
  cases x.fwd
  · exact abs_neg _
  · rfl

theorem vector_norm : ‖x.vectorX‖ ≤ 1 := by
  unfold vectorX
  simp [Prod.norm_def, Pi.norm_single]

namespace Here
variable {x} {p : Priv D} (h : x.Here p)
include h

theorem sample_near :
    dist (x.sample p) (x.l.center Lab.slider) ≤ x.r p 40000 := by
  rw [Prod.dist_eq]
  refine max_le (h.dist_a.trans ?_) ((dist_self _).le.trans (by positivity))
  power_bound h.hb; cost

theorem sample_ball :
    ball (x.sample p) (x.r p 40000) ⊆ x.l.cross Lab.slider := by
  refine (ball_subset_ball' ?_).trans ball_subset_closedBall
  refine (add_le_add le_rfl h.sample_near).trans (le_trans ?_ h.rad)
  power_bound h.hb; cost

theorem angle_bound :
    ABound (x.r p 40000) (x.angle p.n) (x.sample p) (x.b p 40000) :=
  (h.bounds.raw.raw Lab.slider).yaw _ (h.sample_ball (mem_ball_self (by positivity)))

theorem slope_lo :
    P p (-x.k.ey / 100) ≤ |x.slope p| := by
  rw [abs_slope]
  refine le_trans ?_ (h.bounds.raw.yaw _ h.sample_near)
  power_bound h.hb; cost

theorem slope_hi :
    |x.slope p| ≤ P p (x.k.ey / 100) := by
  rw [abs_slope, rawSlope]
  power_bound h.hb [h.angle_bound.norm_fderiv_le (by positivity), x.vector_norm]
  cost

theorem gap {i} (hi : 4 ≤ i) (him : i < x.count p.n) :
    let d := Layout.quantum x.k p.n (Layout.stage x.k p.n i)
    |x.yaw (p, i) true - x.yaw (p, i) false - x.slope p * d| ≤ P p (-x.k.ey / 2) * d := by
  intro d
  have hit : x.Valid (p, i) := ⟨h, him⟩
  have slider : x.who (p, i).2 = Lab.slider := Layout.who_slider hi
  let z := x.crossed (p, i)
  have hd : 0 ≤ d := by unfold d Layout.quantum pitch; positivity
  have fits := h.fits i him
  have near (b) : dist (z b) (x.sample p) ≤ P p (-0.9 * x.k.ey) := by
    rw [Prod.dist_eq]
    refine max_le ((dist_self _).le.trans (by positivity)) ?_
    unfold sample
    rw [← slider]
    exact fits.wide b
  have move : dist (z true - z false) (d • x.vectorX) ≤ P p (-0.01 * x.k.A) * d := by
    simp only [z, crossed, vectorX, Prod.mk_sub_mk, Prod.smul_mk, smul_zero, sub_self]
    rw [Prod.dist_eq]
    refine max_le ((dist_self _).le.trans (by positivity)) ?_
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
    exact fits.toggle slider
  suffices |x.angle p.n (z true) - x.angle p.n (z false) - x.rawSlope p * d| ≤
      P p (-x.k.ey / 2) * d by
    rw [hit.yaw, hit.yaw, slope]
    unfold raw
    rw [slider]
    cases x.fwd
    · dsimp only [Bool.cond_false]
      have negPair (a b c : ℝ) : -a - -b - -c = -(a - b - c) := by vector
      rw [neg_mul, negPair, abs_neg]
      exact this
    · exact this
  refine (changed h.angle_bound (by positivity) ?_ (near _) (near _)
    x.vector_norm hd ?_ move).trans (mul_le_mul_of_nonneg_right ?_ hd)
  · power_bound h.hb
    · positivity
    · cost
  · power_bound h.hb; cost
  · power_bound h.hb; cost

end Here

/-! ## Computing the steps and target -/

theorem tends : Tendsto x.W.n x.W.l atTop := Priv.tendsto x.S x.k

theorem angle_on : RunsROn .nc x.W
    (fun p => x.angle p.n) (fun _ => x.l.cross Lab.slider) := by
  let a := x.l.raw Lab.slider
  have hn := parallel_cases (fun c _ => x.l.cross c) (fun c => (x.l.raw c).narrow)
    (fun c => (x.good.predict.raw c).narrow) x.tends (Runs.const Lab.slider)
  have ha := parallel_cases (fun c => (x.l.raw c).link.dom true)
    (fun c n => readout (x.l.g n) ((x.l.raw c).link.act true n))
    (fun c => (x.good.predict.raw c).link true) x.tends (Runs.const Lab.slider)
  intro β C p e y hy mem
  have hl : RunsR .nc C (fun i => a.loc true (p i).n (y i)) :=
    hy.fst.pair (hy.snd.fst.pair (hn e hy mem).fst)
  refine (ha e hl ?_).snd.snd
  filter_upwards [e.tendsto.eventually x.here, mem] with i h hi
  exact (h.bounds.raw.raw Lab.slider).reaches true _ hi (mem_closedBall_self (by positivity))

theorem runs_slope : RunsR .nc x.W x.slope := by
  have hw (l : x.A.Label) : RunsR .nc x.W (fun _ => x.E.score.origin l) :=
    RunsR.pi fun _ => RunsR.real_intCast (Runs.const _)
  have hs : RunsR .nc x.W x.sample := x.runs_a.pair ((hw _).pair (hw _))
  have hd := hs.fderiv_analytic x.angle_on (guarded_scale (-x.k.lo 40000))
    (moderate_scaleL (x.k.lo 40000))
    (x.here.mono fun _ h => ⟨h.sample_ball, h.angle_bound⟩)
  have hr : RunsR .nc x.W x.rawSlope :=
    hd.clm_apply (show RunsR _ _ (fun _ => x.vectorX) by unfold vectorX; nc)
  unfold slope
  cases x.fwd
  · exact hr.neg
  · exact hr

def step (t : ℕ) (p : Priv D) := x.slope p * Layout.quantum x.k p.n t

theorem runs_step (t) : RunsR .nc x.W (x.step t) ∧
    RunsR .nc x.W (fun p => (x.step t p)⁻¹) := by
  have one (n : ℕ) : (1 : ℝ) ≤ |(2 : ℝ) ^ n| := (one_le_pow₀ one_le_two).trans (le_abs_self _)
  have hpow : RunsR .nc x.W (fun p => (2 : ℝ) ^ Layout.bitsAt x.k (x.W.n p) t) := by nc
  constructor
  · exact x.runs_slope.real_mul (hpow.real_inv
      ((Guarded.const zero_lt_one).mono (Eventually.of_forall fun _ => one _)))
  · simp only [step, mul_inv, Layout.quantum, pitch, inv_inv]
    refine (x.runs_slope.real_inv ?_).real_mul hpow
    exact (guarded_scale (-x.k.ey / 100)).mono (x.here.mono fun _ h => h.slope_lo)

public theorem runs_pow {v : ℝ} (hv : RunsR .nc x.W (fun _ => v)) :
    RunsR .nc x.W (fun p => P p v) := by
  have h : RunsR .nc x.W (fun p => scaleL (x.W.n p)) := by unfold scaleL; nc
  exact h.rpow_const ((Guarded.const zero_lt_one).mono
    (Eventually.of_forall fun _ => one_le_pow₀ one_le_two)) hv

public theorem runs_b (i : ℕ) : RunsR .nc x.W (fun p => x.b p i) :=
  x.runs_pow (x.k.runsQ_lo i).runsR

theorem runs_target (u : Use) : RunsR .nc x.W (u.target x.k) := by
  match u with
  | .tick =>
    exact x.runs_pow (show RunsQ .nc x.W (fun _ => -0.99 * x.k.A) by nc).runsR
  | .terminal true =>
    exact (show RunsR .nc x.W (fun _ => 2 * Real.pi) by nc).real_mul
      (Setting.runsQ_turns x.k (Priv.runs_s (Priv.runs_self x.S x.k)) Runs.n IsPoly.self).runsR
  | .terminal false => exact RunsR.zero

@[expose] public def bias (p : Priv D) :=
  (drift x.l x.fwd p.n (x.total p.n)).yaw (x.g p) (x.origin p) - x.u.target x.k p

theorem runs_bias : RunsR .nc x.W x.bias :=
  (runs_drift x.good x.tends x.fwd (x.runs_total Runs.n IsPoly.self) (x.runs_a.pair .zero)
    (x.here.mono fun _ h => h.inner.trans (by est [x.good.rad]))).snd.snd.sub (x.runs_target _)

/-! ## Tuning -/

@[expose] public section

abbrev selectorMode : NC.Mode := .rate (16 * (2 * x.k.ey))

structure Correct (pick : PrivIndex D → Bool) (lap : Priv D → ℤ) (p : Priv D) : Prop where
  chip : ∀ i, x.who i ≠ Lab.slider → pick (p, i) = false
  near : |x.bias p + ∑ i ∈ Finset.range (x.count p.n), x.yaw (p, i) (pick (p, i))
      - totalYaw (lap p)| ≤ P p (-1.004 * x.k.A)

/-- Bit `chip` chosen at each row to tune total yaw. -/
structure Dial where
  chip : PrivIndex D → Bool
  lap : Priv D → ℤ
  runs_chip : Runs x.selectorMode x.J chip
  runs_lap : Runs x.selectorMode x.W lap
  correct : ∀ᶠ p in x.W.l, x.Correct chip lap p

end

theorem has_dial : Nonempty x.Dial := by
  have hy (b) : EachR .nc x.W (fun p => x.count p.n) (fun p i => x.yaw (p, i) b) := by
    intro _ _ _ e _ ri hi
    exact (x.runs_yaw b).lift (Loop.of_priv e ri hi)
  obtain ⟨lap, f, rl, rf, outcome⟩ := Tune.tune (Layout.stages x.k)
    (yaw := fun p i => x.yaw (p, i)) (step := fun p t => x.step t p)
    (Layout.runs_m x.k Runs.n) (Layout.poly_m x.k IsPoly.self)
    (Layout.count_rate x.k) x.runs_bias hy
    (fun t => (x.runs_step t).1) (fun t => (x.runs_step t).2)
    (x.here.mono fun p h => Layout.ready x.k p.n h.hb h.slope_lo h.slope_hi
      (fun _ hi hj => h.gap hi hj))
  refine ⟨fun y => f y.1 y.2, lap, rf x.extW x.idx (x.valid.mono fun _ h => h.2), rl, ?_⟩
  filter_upwards [x.here, outcome] with p h ok
  exact ⟨fun i e => ok.1 i (not_le.mp fun hi => e (Layout.who_slider hi)),
    ok.2.trans (Layout.accurate x.k p.n h.hb h.slope_hi)⟩

public def dial : x.Dial := Classical.choice x.has_dial

public abbrev chip := x.dial.chip
public abbrev lap := x.dial.lap

end OAI.MathematicalPhysics.NewtonianGravity.Three.CE.Scene
