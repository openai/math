module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstReductionGasIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Similarity.CycleSimilarityAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.Normed.Module.Connected
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Amplify
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model

set_option autoImplicit false

open Drive Cyl Solve Filter Topology
open Red hiding T
open scoped Accelerate FastAdditive FastGear

/-!
# Horizon geometry and pairing

For the launch variation we will modulate each ray using the test response at
its horizon crossing. Common model ingredients for launch and feedback:

* spacetime geometry of the horizon as a graph;
* `normal_wind`: derivative of the gap along rays vs. p(T);
* horizon pairing; the ray integrand of the pairing with stress.

See `Crossing` for the crossing map itself.
-/

open Function

@[expose] public section
abbrev dot : X 4 →L[ℝ] X 4 →L[ℝ] ℝ := (dotCLM _).flip

/-! ## Horizons

`point` parametrizes the section at coordinate time ±1 by direction.
`graph` parametrizes the whole horizon by space point.
`gap` measures distance by coordinate time.
-/

variable (a : Model) {s : Side} {x : X 4} {n y : X 3}

abbrev point (s : Side) := event s Drive.round

lemma unit_sign (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

lemma event_reg (s : Side) (hn : n ≠ 0) : CAt ⊤ (point s) n := by
  unfold point event Drive.round CAt; fun_prop

def graph (s : Side) (y : X 3) := X.cons (s.sign * 4 * len y) y

@[simp] lemma graph_tail : (graph s y).tail = y := by simp [graph]

lemma graph_reg (hy : y ≠ 0) : CAt ⊤ (graph s) y := by
  unfold graph CAt; fun_prop

def gap (s : Side) (x : X 4) := x 0 - graph s x.tail 0

lemma gap_reg (hx : x.tail ≠ 0) : CAt ⊤ (gap s) x := by
  unfold gap graph CAt; fun_prop

lemma graph_scale (hy : y ≠ 0) :
    graph s y = (4 * len y) • point s y := by
  have l := (len_pos.mpr hy).ne'
  apply X.ext_tail
  · simp [graph, point, event]; ring
  · have i : 4 * len y * (0.25 * (len y)⁻¹) = 1 := by field_simp; ring
    simp [point, event, Drive.round, ang, smul_smul, i]

lemma gap_eq (h : gap s x = 0) : x = graph s x.tail :=
  X.ext_tail (sub_eq_zero.mp h) graph_tail.symm

lemma tail_ne (hx : x ≠ 0) (h : gap s x = 0) : x.tail ≠ 0 := by
  intro e; apply hx; rw [gap_eq h, e]; simp [graph]

lemma gap_point (s : Side) (hn : n ≠ 0) : gap s (point s n) = 0 := by
  norm_num [gap, point, event, Drive.round, graph, len_smul, len_ang hn]; ring

def normal (s : Side) (x : X 4) :=
  (a.u.g x).bil (T s x) (X.cons 1 0)

def target (s : Side) (n : X 3) : X 4 →L[ℝ] X 4 :=
  (ContinuousLinearMap.proj 0).smulRight (T s (point s n)) +
  (fderiv ℝ (point s) n).comp (X.tailL 3)

lemma target_eq (s n w) : target s n w = sectionTarget s n w := rfl

lemma target_orth (s : Side) (hn : n ≠ 0) (w) :
    (a.u.g (point s n)).bil (T s (point s n)) (target s n w) = 0 := by
  rw [target_eq, sectionTarget, Mat.bil_add_right]
  rw [Mat.bil_smul_right]
  change w 0 * nullTest s a.u.g Drive.round n + drag s a.u.g Drive.round n _ = _
  rw [a.base.nullTest s n hn, a.base.drag s n hn, mul_zero, zero_add]

lemma t_ne (s : Side) (hx : x ≠ 0) : T s x ≠ 0 :=
  smul_ne_zero (by cases s <;> simp [Side.sign]) hx

lemma target_reg (s : Side) (hn : n ≠ 0) : CAt ⊤ (target s) n := by
  have e := event_reg s hn
  unfold target T
  unfold CAt at *
  fun_prop

lemma target_ne (s : Side) (hn : n ∈ StableAttractors.shell 3)
    {w : X 4} (ht : n ⬝ᵥ w.tail = 0) (hw : w ≠ 0) :
    target s n w ≠ 0 := by
  have nz := ne_zero_of_mem_shell hn
  rw [target_eq, sectionTarget]
  unfold event Drive.round
  rw [X.fderiv_cons (by fun_prop) (by fun_prop),
    fderiv_fun_const_smul (by fun_prop)]
  simp only [smul_apply,
    fderiv_ang_of_mem hn, tanPart, ht, zero_smul, sub_zero]
  intro e
  have w0 : w 0 = 0 := by simpa [T, unit_sign] using congrFun e 0
  rw [w0, zero_smul, zero_add] at e
  apply hw
  refine X.ext_tail w0 ?_
  simpa [show (0.25:ℝ) ≠ 0 by norm_num] using congrArg X.tail e

lemma t_orth (hx : x ≠ 0) (h : gap s x = 0) :
    Future (a.u.g x) dtCov (T s x) := by
  have n := tail_ne hx h
  have l : 0 < 4 * len x.tail := mul_pos (by norm_num) (len_pos.mpr n)
  rw [gap_eq h, graph_scale n, a.base.css _ l, T, smul_comm]
  constructor
  · rw [Mat.bil_smul_left, Mat.bil_smul_right]
    change _ * (_ * nullTest s a.u.g Drive.round _) ≤ 0
    rw [a.base.nullTest s _ n, mul_zero, mul_zero]
  · simpa [point, event, unit_sign] using l.le

lemma graph_orth (hy : y ≠ 0) (s : Side) (v) :
    (a.u.g (graph s y)).bil (T s (graph s y)) (fderiv ℝ (graph s) y v) = 0 := by
  have e : graph s =ᶠ[𝓝 y] fun z => (4 * len z) • point s z :=
    (eventually_ne_nhds hy).mono fun _ nz => graph_scale nz
  rw [e.fderiv_eq, fderiv_fun_smul (by fun_prop) ((event_reg s hy).diff le_top)]
  have l : 0 < 4 * len y := mul_pos (by norm_num) (len_pos.mpr hy)
  rw [graph_scale hy, a.base.css _ l, T, smul_comm]
  have null : (a.u.g (point s y)).bil (s.sign • point s y) (point s y) = 0 := by
    have w : (a.u.g (point s y)).bil _ (s.sign • point s y) = 0 := a.base.nullTest s y hy
    rw [Mat.bil_smul_right] at w
    exact (smul_eq_zero.mp w).resolve_left (by cases s <;> simp [Side.sign])
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply]
  rw [Mat.bil_smul_left, Mat.bil_add_right, Mat.bil_smul_right, Mat.bil_smul_right,
    null]
  rw [show (a.u.g (point s y)).bil (s.sign • point s y) (fderiv ℝ (point s) y v) = 0
    from a.base.drag s y hy v]
  simp

lemma chart_eq (s : Side) : (fun z => gap s z • X.cons 1 0 + graph s z.tail) = id := by
  ext1; apply X.ext_tail <;> simp [gap]

/-- g(T,·) on the horizon is conormal; the factor (`normal`) is its
coordinate-time component. -/
lemma normal_eq (hx : x ≠ 0) (h : gap s x = 0) (v) :
    (a.u.g x).bil (T s x) v = a.normal s x * fderiv ℝ (gap s) x v := by
  have n := tail_ne hx h
  have d := (graph_reg (s := s) n).diff le_top
  have e := congrArg (fun f => fderiv ℝ f x v) (chart_eq s)
  have p := (gap_reg (s := s) n).diff le_top
  rw [fderiv_fun_add (by fun_prop) (by fun_prop),
      fderiv_fun_smul p (by fun_prop),
      fderiv_fun_comp x d (by fun_prop)] at e
  have e : fderiv ℝ (gap s) x v • X.cons 1 0 +
      fderiv ℝ (graph s) x.tail (fderiv ℝ X.tail x v) = v := by simpa using e
  have w := a.graph_orth n s
  rw [← gap_eq h] at w
  nth_rw 1 [← e]
  rw [Mat.bil_add_right, w, add_zero, Mat.bil_smul_right, smul_eq_mul, mul_comm]
  rfl

lemma graph_ne (s : Side) (hy : y ≠ 0) : graph s y ≠ 0 :=
  fun h => hy (by rw [← graph_tail (s := s) (y := y), h]; rfl)

lemma normal_ne (hx : x ≠ 0) (h : gap s x = 0) : a.normal s x ≠ 0 := by
  intro e
  have w := a.normal_eq hx h ((a.u.g x).inv.mv (T s x))
  rw [(a.temp x hx).isMetric.bil_inv_mv_right, e, zero_mul] at w
  exact t_ne s hx (dotProduct_self_eq_zero.mp w)

lemma normal_cont (hx : x ≠ 0) : ContinuousAt (a.normal s) x := by
  have h : CAt 12 (a.normal s) x :=
    (a.base.reg x hx).bil (by unfold T CAt; fun_prop) contDiffAt_const
  exact h.continuousAt

lemma normal_sign_aux {x' : X 4} (hx : x ≠ 0) (h : gap s x = 0)
    (hx' : x' ≠ 0) (h' : gap s x' = 0)
    (le : a.normal s x ≤ 0) (ge : 0 ≤ a.normal s x') : False := by
  have c : IsPreconnected ({0}ᶜ : Set (X 3)) :=
    (isConnected_compl_singleton_of_one_lt_rank (by
      rw [← Module.finrank_eq_rank]; norm_num [X]) 0).isPreconnected
  have d : ContinuousOn (a.normal s ∘ graph s) {0}ᶜ := fun y hy =>
    ((normal_cont a (graph_ne s hy)).comp (graph_reg hy).continuousAt).continuousWithinAt
  rw [gap_eq h] at le
  rw [gap_eq h'] at ge
  obtain ⟨z, n, e⟩ := c.intermediate_value (tail_ne hx h) (tail_ne hx' h') d ⟨le, ge⟩
  exact a.normal_ne (graph_ne s n) (by simp [gap]) e

/-- The factor needn't be computed: it's nonzero, hence of constant
sign on each horizon (off the origin). -/
lemma normal_sign {x' : X 4} (hx : x ≠ 0) (h : gap s x = 0)
    (hx' : x' ≠ 0) (h' : gap s x' = 0) : 0 < a.normal s x * a.normal s x' := by
  rcases lt_or_gt_of_ne (a.normal_ne hx h) with p|p
  · exact mul_pos_of_neg_of_neg p (not_le.mp (a.normal_sign_aux hx h hx' h' p.le))
  · exact mul_pos p (not_le.mp (fun le => a.normal_sign_aux hx' h' hx h le p.le))

/-! ### Rays -/

variable {z : RayPt} {p : X 3}

lemma rays_ev (hz : z ∈ rays) : ∀ᶠ y in 𝓝 z, y ∈ rays :=
  (continuous_fst.continuousAt.eventually_ne hz.1).and
    (continuous_snd.continuousAt.eventually_ne hz.2)

def cov (x : X 4) (p : X 3) := Ray.cov (a.u.g x) 0 p

def clock (x : X 4) (p : X 3) := Ray.clock (a.u.g x) 0 p

def charge (z : RayPt) := z.1 ⬝ᵥ a.cov z.1 z.2

lemma rad (hx : x ≠ 0) (hp : p ≠ 0) : 0 < Ray.radicand (a.u.g x) 0 p :=
  (Ray.radicand_zero_pos (a.temp _ hx)).2 hp

lemma clock_pos (hx : x ≠ 0) (hp : p ≠ 0) : 0 < a.clock x p :=
  Ray.clock_pos (a.temp _ hx) (a.rad hx hp)

lemma medium : (2:ℕ∞) ≤ a.q := by exact_mod_cast show 2 ≤ a.q from le_trans (by decide) a.large
lemma room_one : (1:ℕ∞) ≤ a.q := le_trans (by decide) a.medium

lemma good (hx : x ≠ 0) (hp : p ≠ 0) :
    Ray.Good a.u.g 0 (x 0) (x.tail, p) := by
  rw [Ray.good_null, Ray.event]
  dsimp
  rw [X.cons_tail]
  exact ⟨⟨(a.tempAt hx).smooth.lower a.medium, (a.tempAt hx).eventually_temporal⟩, hp⟩

lemma trip_reg (hz : z ∈ rays) :
    CAt a.q (fun y : RayPt => (a.u.g y.1, (0:ℝ), y.2)) z :=
  ((a.tempAt hz.1).smooth.comp z contDiffAt_fst).prodMk (contDiffAt_const.prodMk contDiffAt_snd)

lemma cov_reg (hz : z ∈ rays) : CAt a.q (uncurry a.cov) z := by
  have w := ((Ray.cov_reg (a.temp _ hz.1) (a.rad hz.1 hz.2)).lower le_top).comp z (a.trip_reg hz)
  exact w

lemma clock_reg (hz : z ∈ rays) : CAt a.q (uncurry a.clock) z := by
  have w := ((Ray.clock_reg (a.temp _ hz.1) (a.rad hz.1 hz.2)).lower le_top).comp z (a.trip_reg hz)
  exact w

lemma cov_scale (x p) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    a.cov (r • x) (t • p) = t • a.cov x p := by
  unfold cov
  rw [a.base.css _ hr]
  simpa using Ray.cov_dil (a.u.g x) 0 ht.le p

lemma signed_charge (s x p) : T s x ⬝ᵥ a.cov x p = s.sign * a.charge (x, p) :=
  smul_dotProduct ..

lemma vel_dot (hx : x ≠ 0) (p v) :
    (a.u.g x).bil v (Ray.vel (a.u.g x) 0 p) = v ⬝ᵥ a.cov x p :=
  (a.temp x hx).isMetric.bil_inv_mv_right _ _

lemma charge_sign (hx : x ≠ 0) (h : gap s x = 0) (p) :
    s.sign * a.charge (x, p) ≤ 0 := by
  rw [← signed_charge, ← vel_dot _ hx]
  exact (a.temp _ hx).bil_nonpos (a.t_orth hx h)
    (Ray.future_vel (a.temp _ hx) le_rfl _)

lemma velocity (hx : x ≠ 0) (hp : p ≠ 0) :
    (wind a.u.g x p).1 = a.clock x p • Ray.vel (a.u.g x) 0 p := by
  simpa [Ray.velocity, Ray.tick, Ray.event] using! (a.good hx hp).base

lemma normal_wind (hx : x ≠ 0) (hp : p ≠ 0) (h : gap s x = 0) :
    a.normal s x * fderiv ℝ (gap s) x (wind a.u.g x p).1 =
      a.clock x p * (T s x ⬝ᵥ a.cov x p) := by
  rw [← normal_eq _ hx h, velocity _ hx hp, Mat.bil_smul_right, vel_dot _ hx, smul_eq_mul]

/-! ### Data on the horizon -/

abbrev Deck := X 3 × X 3
def endpt (s : Side) (d : Deck) := (graph s d.1, d.2)

variable {d : Deck}

lemma end_reg (n : d.1 ≠ 0) (s k) : CAt k (endpt s) d :=
  (((graph_reg n).lower le_top).comp d contDiffAt_fst).prodMk contDiffAt_snd

lemma breg (hz : z ∈ rays) : CAt a.q (uncurry a.u.b) z :=
  thaws_const.mp a.reg.snd.freeze.br _ _ hz.1 hz.2

/-! ### Moment on a horizon -/

open MeasureTheory Red.Angular

def factor (x : X 4) := ((len x)^2 * Real.sqrt |(a.u.g x).det|)⁻¹

lemma factor_pos (hx : x ≠ 0) : 0 < a.factor x := by
  have := len_pos.mpr hx
  have := (a.temp _ hx).isMetric.det
  unfold factor; positivity

lemma factor_reg (hx : x ≠ 0) : CAt a.q a.factor x := by
  have n := (a.temp _ hx).isMetric.det
  exact ((show CAt a.q (fun x => len x ^ 2) x by unfold CAt; fun_prop).mul
    (((a.tempAt hx).smooth.det.norm ℝ n).sqrt (by simpa))).inv (by positivity)

def low (x : X 4) : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap {
    toFun f := a.factor x • f.pull (a.u.g x)
    map_add' := by intros; simp [smul_add]
    map_smul' := by intros; simp only [Mat.smul_pull, RingHom.id_apply]; exact smul_comm .. }

lemma low_eq (x : X 4) (f : Met) : a.low x (f x) = lower a.u.g f x := rfl

lemma low_reg (hx : x ≠ 0) (A : Mat 4) :
    CAt a.q (fun p => a.low p.1 p.2) (x, A) := by
  have h := ((a.factor_reg hx).comp (f := Prod.fst) (x, A) contDiffAt_fst).smul
    (CAt.pull contDiffAt_snd ((a.tempAt hx).smooth.comp (x, A) contDiffAt_fst))
  exact h

def slot (u v : X 4) : Mat 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun f := f.bil u v
    map_add' _ _ := Mat.add_bil _ _ _ _
    map_smul' _ _ := Mat.smul_bil _ _ _ _ }

lemma low_kernel (hx : x ≠ 0) (p u v) :
    (a.low x (Red.kernel (a.u.g x) p)).bil u v =
      a.factor x * (a.clock x p * (u ⬝ᵥ a.cov x p) * (v ⬝ᵥ a.cov x p)) := by
  have w (y) : y ⬝ᵥ a.cov x p =
      Ray.vel (a.u.g x) 0 p ⬝ᵥ (a.u.g x).mv y := by
    rw [← vel_dot _ hx, (a.base.symm x).bil, Mat.bil_eq_dot]
  change (a.factor x • (Red.kernel _ p).pull (a.u.g x)).bil u v = _
  rw [Mat.smul_bil, Mat.pull_bil, Similarity.kernel_bil,
    w, w, clock, Ray.clock_eq (a.temp _ hx), smul_eq_mul]

/-- Lower indices in the stress formula (p integrated on the radial belt). -/
lemma moment (hx : x ≠ 0) {d : Br} (hd : Gas 4 d) (u v) :
    (lower a.u.g (mom a.u.g d) x).bil u v =
      ∫ p in belt, a.factor x * Red.shell p * a.clock x p *
        (u ⬝ᵥ a.cov x p) * (v ⬝ᵥ a.cov x p) * d x p := by
  let f := fun p => (Red.shell p * d x p) • Red.kernel (a.u.g x) p
  have i : IntegrableOn f belt := by
    refine ContinuousOn.integrableOn_compact Angular.compact fun p hp => ?_
    have n := Angular.ne_zero hp
    have c : ContinuousAt (d x) p :=
      (hd.reg _ _ hx n).continuousAt.comp (f := Prod.mk x) (by fun_prop)
    have k : ContinuousAt (Red.kernel (a.u.g x)) p :=
      (Red.smoothKernel (a.temp _ hx) n).continuousAt.comp (f := Prod.mk _) (by fun_prop)
    exact ((shell_cont.continuousAt.mul c).smul k).continuousWithinAt
  change ((slot u v).comp (a.low x)) (∫ p, f p) = _
  have e : (∫ p in belt, f p) = ∫ p, f p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp; simp [f, shell_zero hp]
  rw [← e, ← ContinuousLinearMap.integral_comp_comm _ i]
  refine setIntegral_congr_fun Angular.compact.measurableSet (fun p hp => ?_)
  dsimp only [f]
  rw [map_smul]
  change (_ : ℝ) • (a.low x (Red.kernel _ p)).bil u v = _
  rw [a.low_kernel hx, smul_eq_mul]
  ring

/-! ### Pairing -/

def read (w : Response) (g : Met) (s : Side) (n : X 3) :=
  (g (point s n)).bil (T s (point s n)) (target s n (w s n))

lemma pair_eq (w : Response) (g : Met) :
    pairing w g = total (read w g) := rfl

def Spot (g : Met) := ∀ x, x ≠ 0 → ContinuousAt g x

lemma low_spot {f} (c : Spot f) : Spot (lower a.u.g f) := by
  intro x hx
  have w := (a.low_reg hx (f x)).continuousAt.comp (f := fun y => (y, f y)) (x := x)
    (continuousAt_id.prodMk_nhds (c _ hx))
  exact w

lemma read_cont {w : Response} {g} (hw : Tone w) (c : Spot g) (s) :
    ContinuousOn (read w g s) (StableAttractors.shell 3) := by
  intro n hn
  have h := ne_zero_of_mem_shell hn
  have p := (event_reg s h).continuousAt
  have t : ContinuousAt (fun x => T s (point s x)) n := (continuousAt_const (y := s.sign)).smul p
  have v := (target_reg s h).continuousAt.clm_apply (hw.reg s _ h).continuousAt
  have q := (c _ (event_ne_zero s Drive.round n)).comp (f := point s) p
  have r := Mat.smooth_bil.continuous.continuousAt.comp
    (f := fun x => (g (point s x), T s (point s x), target s x (w s x)))
    (q.prodMk_nhds (t.prodMk_nhds v))
  exact r.continuousWithinAt

lemma read_int {w : Response} {g} (hw : Tone w) (c : Spot g) (s) :
    Integrable (read w g s) (area 3) :=
  integrable_area (read_cont hw c s)

lemma strength_le (w : Response) (s) : Pitch.strength (w s) ≤ power w := by
  cases s
  · exact le_add_of_nonneg_right (Pitch.nonneg _)
  · exact le_add_of_nonneg_left (Pitch.nonneg _)

lemma tone_cost {w : ℋ Response} (h : Ev (Tone w ∧ power w ≤ 1)) (s) :
    Ev (Pitch.strength (w s) ≤ (1:ℝ)^2) :=
  h.mono fun hw => by rw [one_pow]; exact (strength_le _ _).trans hw.2

lemma tone_base {w : ℋ Response} (h : Ev (Tone w ∧ power w ≤ 1)) (s x)
    (hx : x ≠ 0) : LSqJet 0 (w s) x 1 :=
  Pitch.bound_zero (h.mono fun hw => ⟨hw.1.field _, hw.1.reg _⟩) (tone_cost h s) hx

lemma tone_area {w : ℋ Response} (h : Ev (Tone w ∧ power w ≤ 1)) (s) :
    ordinary.LTwo (area 3) (w s) 1 :=
  Pitch.bound_area (h.mono fun hw => hw.1.cont _) (tone_cost h s)

lemma high_unit {w : ℋ Response} {m : ℋ ℕ} (h : High m w) : Ev (Tone w ∧ power w ≤ 1) :=
  Ev.and_iff.mpr ⟨h.tone, h.unit.mono fun e => e.le⟩

lemma pairing_pos {w : Response} (hw : Tone w) {g} (c : Spot g) {b : ℝ}
    (h : ∀ s n, n ∈ StableAttractors.shell 3 → b * len (w s n)^2 ≤ read w g s n) :
    b * power w ≤ pairing w g := by
  have i (s) : b * Pitch.strength (w s) ≤ ∫ n, read w g s n ∂area 3 := by
    rw [Pitch.strength, ← integral_const_mul]
    apply integral_mono_ae _ (read_int hw c _)
    · exact (ae_area 3).mono (h s)
    · have := hw.cont s
      exact integrable_area (by fun_prop)
  rw [power, total, mul_add]
  exact add_le_add (i _) (i _)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Model
