module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.SeamHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp

/-!
# Preparing seam controls

PRS I.D.1–2. On both sides of the seam we use the normalized momentum
`t = z / √(2 q)`. Transition on profiles is then the fixed involution
`t ↦ t⁻¹`. For each value `a` of a trip selector we use its frozen profile
and multiply by 1 plus a dictionary evaluation, with orientation chosen
to preserve this transition on the two sides. Profiles are smooth with
fixed compact support in positive `t`.

The seam constraint then has a particularly simple ODE reduction.
We treat this algebra here, allowing both radius and tilt of the seam
to vary. A `Beat` bundles instantaneous values of controls; a `Knot`
adds the ODE variable A. `B` denotes radial derivative of P (different
from manuscript B).

For a trial path we prescribe p (one side), R (normalized *inverse*
radius), and the profile controls `State`, by polishing raw inputs
(iterated constant-coefficient backsolve). Then we solve for A using
these data. All this is causal from the future.

Our `lens` for a given side tests the resulting normalized profile,
not directly the dictionary control. This will allow accurate tests
for modes even with just continuous effective inputs.

We verify the resulting Harness except for mode testing (`of_display`);
then we give the effective projections and prove the mode properties
(`response`, `display`). The result is `Harness.provider`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Harness

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped FilterAll

/-!
## Spatial control dictionary

A dictionary parametrized by bounded sequences. Evaluation at a point
depends linearly on the sequence, smoothly on the point (in operator
norm), with a dense range of continuous functions on any compact set.
We use the resolvent of the shift so the dictionary includes all
polynomials in the sigmoid.
-/

section
namespace Keys
open Set Filter Topology BoundedContinuousFunction
open scoped ContDiff FastInstances

abbrev Z := ℕ →ᵇ ℝ

def shift : Z →L[ℝ] Z where
  toFun v := v.compContinuous ⟨Nat.succ, continuous_of_discreteTopology⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_compContinuous _

def D (t : ℝ) : Z →L[ℝ] Z := 1 - t.sigmoid • shift

/-- Evaluate a control sequence. -/
def readout (t : ℝ) : Z →L[ℝ] ℝ :=
  (evalCLM ℝ 0).comp (Ring.inverse (D t))

section
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {x : A} (h : ‖x‖ ≤ 1)
include h

theorem unit' (t : ℝ) : IsUnit (1 - t.sigmoid • x) := by
  refine isUnit_one_sub_of_norm_lt_one ?_
  rw [norm_smul, Real.norm_of_nonneg (Real.sigmoid_pos _).le]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (Real.sigmoid_pos _).le h) (Real.sigmoid_lt_one _)

theorem smooth' : ContDiff ℝ ∞ (fun t : ℝ => Ring.inverse (1 - t.sigmoid • x)) := by
  refine contDiff_iff_contDiffAt.mpr fun t =>
    (contDiffAt_ringInverse ℝ (unit' h t).unit).comp (f := fun t : ℝ => 1 - t.sigmoid • x) t ?_
  exact contDiffAt_const.sub ((contDiff_sigmoid.of_le le_top).contDiffAt.smul contDiffAt_const)

end

theorem norm_shift : ‖shift‖ ≤ 1 :=
  shift.opNorm_le_bound zero_le_one (fun v => by rw [one_mul]; exact v.norm_compContinuous_le _)

theorem unit (t) : IsUnit (D t) := unit' (x := shift) norm_shift t

theorem smooth : ContDiff ℝ ∞ readout :=
  contDiff_const.clm_comp (smooth' (x := shift) norm_shift)

theorem readout_rec (v : Z) (t : ℝ) :
    readout t v = v 0 + t.sigmoid * readout t (shift v) := by
  rw [← sub_eq_iff_eq_add, ← smul_eq_mul, ← map_smul, ← map_sub]
  change (evalCLM ℝ 0) ((Ring.inverse (D t) * D t) v) = _
  rw [Ring.inverse_mul_cancel _ (unit t)]
  rfl

def cons (a : ℝ) (v : Z) : Z :=
  .ofNormedAddCommGroup (fun n => Nat.casesOn n a (⇑v)) continuous_of_discreteTopology
    (max ‖a‖ ‖v‖) (by
      rintro (_|n)
      · exact le_max_left _ _
      exact le_trans (v.norm_coe_le_norm n) (le_max_right _ _))

theorem readout_cons (t a : ℝ) (v : Z) :
    readout t (cons a v) = a + t.sigmoid * readout t v := by
  rw [readout_rec, show shift (cons a v) = v by ext n; rfl]
  rfl

variable {X : Type} [TopologicalSpace X] (t : X → ℝ)

def alg : Subalgebra ℝ C(X, ℝ) where
  carrier := {f | ∀ v, ∃ w, ∀ x, readout (t x) w = f x * readout (t x) v}
  add_mem' hf hg v := by
    obtain ⟨w, e⟩ := hf v
    obtain ⟨w', e'⟩ := hg v
    exact ⟨w+w', fun x => by rw [map_add, e, e', ← add_mul]; rfl⟩
  mul_mem' hf hg v := by
    obtain ⟨w, e⟩ := hg v
    obtain ⟨w', e'⟩ := hf w
    exact ⟨w', fun x => by rw [e', e, ← mul_assoc]; rfl⟩
  algebraMap_mem' a v := ⟨a • v, fun x => by rw [map_smul]; rfl⟩

theorem alg_dense [CompactSpace X] (hc : Continuous t) (hi : Function.Injective t) :
    (alg t).topologicalClosure = ⊤ := by
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro x y h
  let f : C(X, ℝ) := ⟨_, contDiff_sigmoid.continuous.comp hc⟩
  refine ⟨_, ⟨f, fun v => ⟨cons 0 v, fun x => ?_⟩, rfl⟩,
    Real.sigmoid_strictMono.injective.ne (hi.ne h)⟩
  rw [readout_cons, zero_add]
  rfl

/-- Approximate on a compact set parameterized by the evaluation point. -/
theorem approx [CompactSpace X] (hc : Continuous t) (hi : Function.Injective t)
    {f : X → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∃ v, ∀ x, |readout (t x) v - f x| < ε := by
  let F : C(X, ℝ) := ⟨f, hf⟩
  have h : F ∈ (alg t).topologicalClosure := by rw [alg_dense t hc hi]; trivial
  obtain ⟨g, hg, d⟩ := Metric.mem_closure_iff.mp h _ he
  obtain ⟨v, e⟩ := hg (cons 1 0)
  refine ⟨v, fun x => ?_⟩
  rw [e, readout_cons, map_zero, mul_zero, add_zero, mul_one, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist (f := g) (g := F) x).trans_lt (by rwa [dist_comm])

/-- Approximate with a factor to keep a prescribed zero set. -/
theorem approx_factor [CompactSpace X] (hc : Continuous t) (hi : Function.Injective t)
    {f b : X → ℝ} (hf : Continuous f) (hb : Continuous b) (hn : ∀ x, 0 ≤ b x)
    (hz : ∀ x, b x = 0 → f x = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ v, ∀ x, |b x * readout (t x) v - f x| < ε := by
  let B : C(X, ℝ) := ⟨b, hb⟩
  let d x := b x + max (ε/2 - |f x|) 0
  have hd x : 0 < d x := by
    rcases (hn x).eq_or_lt with h|h
    · simp [d, hz x h.symm, ← h, half_pos he]
    · exact add_pos_of_pos_of_nonneg h (le_max_right _ _)
  let g x := f x / d x
  have cg : Continuous g := hf.div (hb.add ((continuous_const.sub hf.abs).max continuous_const))
    (fun x => (hd x).ne')
  obtain ⟨v, hv⟩ := approx t hc hi cg (div_pos (half_pos he) (show 0 < ‖B‖ + 1 by positivity))
  refine ⟨v, fun x => ?_⟩
  rw [← add_halves ε]
  refine lt_of_le_of_lt (abs_sub_le _ (b x * g x) _) (add_lt_add_of_lt_of_le ?_ ?_)
  · rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_right
      ((B.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one))
      (abs_nonneg _)).trans_lt ((lt_div_iff₀' (by positivity)).mp (hv x))
  · have h : f x = d x * g x := (mul_div_cancel₀ _ (hd x).ne').symm
    rw [abs_sub_comm, h, ← sub_mul, abs_mul,
      show d x - b x = _ from add_sub_cancel_left _ _, abs_of_nonneg (le_max_right _ _)]
    by_cases he' : ε/2 ≤ |f x|
    · rw [max_eq_right (sub_nonpos.mpr he'), zero_mul]
      exact (half_pos he).le
    · calc
        _ ≤ d x * |g x| := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (hn x)) (abs_nonneg _)
        _ = |f x| := by rw [h, abs_mul, abs_of_pos (hd _)]
        _ ≤ ε/2 := (not_le.mp he').le

end Keys
end

/-! ## Seam feed profile -/

section

open Filter Topology Set MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed Swift

open Sphere

/-- Conversion factor between normalized and absolute seam momenta. -/
def speed (q : ℝ) := √(2*q)

theorem speed_pos {q} (h : 0 < q) : 0 < speed q :=
  Real.sqrt_pos.mpr (mul_pos zero_lt_two h)

theorem speed_sq {q} (h : 0 < q) : speed q ^ 2 = 2*q :=
  Real.sq_sqrt (mul_pos zero_lt_two h).le

theorem speed_smooth {q} (h : 0 < q) : ContDiffAt ℝ ∞ speed q :=
  (contDiffAt_const.mul contDiffAt_id).sqrt (mul_pos zero_lt_two h).ne'

theorem speed_exchange {q} (h : 0 < q) (t : ℝ) :
    speed q * t⁻¹ = 2*q / (speed q * t) := by
  rw [← speed_sq h, pow_two, ← div_div, mul_div_cancel_right₀ _ (speed_pos h).ne', div_eq_mul_inv]

section
variable (R : Run) (i : Bool)

def cue (i : Bool) (t : ℝ) : ℝ :=
  match i with
  | false => 1 - (1 + t^2)⁻¹
  | true => (1 + t^2)⁻¹

theorem cue_other {t} (ht : 0 < t) : cue (!i) (t⁻¹) = cue i t := by
  cases i <;> simp only [Bool.not_false, Bool.not_true, cue] <;> field_simp <;> ring

theorem cue_smooth : ContDiff ℝ ∞ (cue i) := by
  have h : ContDiff ℝ ∞ (cue true) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun _ => by dsimp; positivity)
  cases i
  · exact contDiff_const.sub h
  · exact h

theorem cue_inj : InjOn (cue i) (Ioi 0) := by
  intro x hx y hy h
  have h' : x ^ 2 = y ^ 2 := by cases i <;> simpa [cue] using h
  exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp h'

def pitch (a : ℝ) := speed ((R.shore i a).r.q 0)

theorem pitch_pos (a) : 0 < pitch R i a := speed_pos (R.shore i a).q_seam

theorem pitch_other (a) : pitch R (!i) a = pitch R i a :=
  congrArg speed (R.shore i a).other_q

theorem pitch_smooth : ContDiff ℝ ∞ (pitch R i) :=
  contDiff_iff_contDiffAt.mpr fun a =>
    (speed_smooth (R.shore i a).q_seam).comp a (R.q i).contDiffAt

theorem pitch_lower : ∃ d > 0, ∀ a, d ≤ pitch R i a := by
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (pitch_smooth R i).continuous.continuousOn
  refine ⟨_, pitch_pos R i a, fun b => ?_⟩
  suffices ∃ c ∈ Icc 0 1, R.ξ c = R.ξ b by
    obtain ⟨c, hc, e⟩ := this
    refine (ha hc).trans_eq ?_
    unfold pitch Run.shore
    simp only [e]
  rcases le_total b 0 with hb|hb
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, by rw [R.trip.early b hb, R.trip.early 0 le_rfl]⟩
  rcases le_total 1 b with hb'|hb'
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, by rw [R.trip.late b hb', R.trip.late 1 le_rfl]⟩
  exact ⟨b, ⟨hb, hb'⟩, rfl⟩

abbrev State := ℝ × Keys.Z

def ground (a t : ℝ) := (R.shore i a).r.f 0 (pitch R i a * t)

/-- Controlled profile at normalized momentum. -/
def keyed (p : State) (t : ℝ) :=
  ground R i p.1 t * (1 + Keys.readout (cue i t) p.2)

theorem keyed_zero (a t) : keyed R i (a, 0) t = ground R i a t := by simp [keyed]

theorem ground_other (a) {t} (ht : 0 < t) :
    ground R (!i) a t⁻¹ = ground R i a t := by
  rw [ground, pitch_other, pitch, speed_exchange (R.shore i a).q_seam]
  exact (R.shore i a).other_f _ (mul_pos (pitch_pos R i a) ht)

theorem keyed_other (p) {t} (ht : 0 < t) :
    keyed R (!i) p t⁻¹ = keyed R i p t := by
  rw [keyed, keyed, ground_other _ _ _ ht, cue_other i ht]

theorem ground_smooth : ContDiff ℝ ∞ (Function.uncurry (ground R i)) :=
  (R.f i).comp (contDiff_fst.prodMk (((pitch_smooth R i).comp contDiff_fst).mul contDiff_snd))

theorem keyed_smooth : ContDiff ℝ ∞ (Function.uncurry (keyed R i)) := by
  refine ((ground_smooth R i).comp (contDiff_fst.fst.prodMk contDiff_snd)).mul
    (contDiff_const.add ?_)
  exact (Keys.smooth.comp ((cue_smooth i).comp contDiff_snd)).clm_apply contDiff_fst.snd

theorem ground_nonneg (a t) : 0 ≤ ground R i a t :=
  ((R.shore i a).frozen (R.shore i a).zero_mem).f_nonneg _

theorem ground_support : ∃ L > 0, ∃ U, ∀ a t, ground R i a t ≠ 0 → t ∈ Icc L U := by
  obtain ⟨d, hd, h⟩ := pitch_lower R i
  refine ⟨d / 10000, div_pos hd (by norm_num), 10000/d, fun a t hg => ?_⟩
  have bound (j) (s : ℝ) (hs : ground R j a s ≠ 0) :
      pitch R j a * s ∈ Ioo 0 10000 :=
    ((R.shore j a).frozen (R.shore j a).zero_mem).support _ hs
  obtain ⟨h₁, h₂⟩ := bound i t hg
  have ht := pos_of_mul_pos_right h₁ (pitch_pos R i a).le
  have h₃ := (bound (!i) t⁻¹ (by rwa [ground_other _ _ _ ht])).2
  rw [pitch_other, ← div_eq_mul_inv, div_lt_iff₀ ht] at h₃
  refine ⟨(div_le_iff₀' (by norm_num)).mpr ((h a).trans h₃.le),
    (le_div_iff₀' hd).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_right (h a) ht.le).trans h₂.le

theorem keyed_ground {p t} (h : keyed R i p t ≠ 0) : ground R i p.1 t ≠ 0 :=
  left_ne_zero_of_mul h

theorem keyed_support : ∃ L > 0, ∃ U, ∀ p t, keyed R i p t ≠ 0 → t ∈ Icc L U := by
  obtain ⟨_, hl, _, h⟩ := ground_support R i
  exact ⟨_, hl, _, fun p t hk => h _ t (keyed_ground R i hk)⟩

theorem keyed_nonneg (a) : ∀ᶠ p in 𝓝 (a, 0), ∀ t, 0 ≤ keyed R i p t := by
  obtain ⟨L, _, U, h⟩ := keyed_support R i
  have e : ∀ᶠ p : State in 𝓝 (a, 0), ∀ t ∈ Icc L U, 0 < 1 + Keys.readout (cue i t) p.2 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have c : Continuous (fun z : State × ℝ => 1 + Keys.readout (cue i z.2) z.1.2) :=
      continuous_const.add ((Keys.smooth.comp
        ((cue_smooth i).comp contDiff_snd)).clm_apply contDiff_fst.snd).continuous
    exact c.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [e] with p hp t
  by_cases hk : keyed R i p t = 0
  · exact hk.ge
  exact mul_nonneg (ground_nonneg ..) (hp t (h _ _ hk)).le

theorem keyed_empty (h : R.inner = false) {p : State} (hp : p.1 ≤ 0) (t) :
    keyed R i p t = 0 := by
  let s := R.shore i p.1
  have he : R.ξ p.1 = 0 := by simp [R.trip.early _ hp, h]
  have hv : ¬s.p.Live := fun h => (R.trip.stair.live _ |>.mp h).ne' he
  rw [keyed, ground, Shore.f]
  simp only [show R.shore i p.1 = s from rfl, zero_add,
    ((s.valid.vacuum hv s.i).2.2 _ s.m_dom).f, mul_zero, zero_mul]

/-! ### Moments -/

def moment (j : ℤ) (p : State) := Radial.moment j (keyed R i p)

theorem moment_other (j p) : moment R (!i) j p = moment R i (-j) p := by
  have h : (fun x => x⁻¹) '' Ioi (0 : ℝ) = Ioi 0 := by
    rw [image_inv_eq_inv]
    ext
    simp
  have hd (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :=
    (hasDerivAt_inv (mem_Ioi.mp hx).ne').hasDerivWithinAt (s := Ioi 0)
  unfold moment Radial.moment
  nth_rw 1 [← h]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun x => -(x^2)⁻¹)
    measurableSet_Ioi hd inv_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  rw [abs_neg, abs_of_pos (by positivity), smul_eq_mul, keyed_other R i p hx, inv_zpow, zpow_neg]
  field_simp

theorem moment_scale (f : ℝ → ℝ) {s} (hs : 0 < s) (j : ℤ) :
    Radial.moment j (fun z => f (z / s)) = s ^ j * Radial.moment j f := by
  have h := image_mul_left_Ioi hs 0
  rw [mul_zero] at h
  have hd (x : ℝ) (_ : x ∈ Ioi 0) :
      HasDerivWithinAt (fun y => s * y) s (Ioi 0) x := by
    have h' := ((hasDerivAt_id' x).const_mul s).hasDerivWithinAt (s := Ioi 0)
    rwa [mul_one] at h'
  unfold Radial.moment
  nth_rw 1 [← h]
  rw [integral_image_eq_integral_abs_deriv_smul (f' := fun _ => s)
    measurableSet_Ioi hd (mul_right_injective₀ hs.ne').injOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  dsimp only
  rw [abs_of_pos hs, smul_eq_mul, mul_div_cancel_left₀ x hs.ne', mul_zpow]
  field_simp

def kernel (j : ℤ) (x : ℝ × ℝ) := x.1 ^ 2 * x.2 ^ j / x.2

theorem kernel_smooth (j) {x : ℝ × ℝ} (h : 0 < x.2) :
    ContDiffAt ℝ ∞ (kernel j) x := by
  refine ((contDiffAt_fst.pow 2).mul ?_).div contDiffAt_snd h.ne'
  cases j
  · exact contDiffAt_snd.pow _
  · exact (contDiffAt_snd.pow _).inv (pow_ne_zero _ h.ne')

def density (j : ℤ) (p : State) (t : ℝ) := kernel j (keyed R i p t, t)

theorem density_smooth (j p) {t} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun y : State × ℝ => density R i j y.1 y.2) (p, t) :=
  ContDiffAt.comp (p, t) (f := fun y => (Function.uncurry (keyed R i) y, y.2)) (kernel_smooth j ht)
    (((keyed_smooth R i).prodMk contDiff_snd).contDiffAt)

theorem density_continuous (j p) {S} (h : S ⊆ Ioi 0) :
    ContinuousOn (density R i j p) S :=
  fun _ ht => ((density_smooth R i j p (h ht)).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem moment_compact (j) :
    ∃ L U, 0 < L ∧ L ≤ U ∧ ∀ p, moment R i j p = ∫ t in Icc L U, density R i j p t := by
  obtain ⟨L, hL, U, h⟩ := keyed_support R i
  refine ⟨L, max L U, hL, le_max_left .., fun p =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun t ht => hL.trans_le ht.1) ?_⟩
  intro t ht
  have hv : keyed R i p t = 0 := by
    by_contra hk
    exact ht.2 ⟨(h _ _ hk).1, le_max_of_le_right (h _ _ hk).2⟩
  simp [hv]

theorem moment_integral (j) :
    ∃ L U, uIcc L U ⊆ Ioi 0 ∧ ∀ p, moment R i j p = ∫ t in L..U, density R i j p t := by
  obtain ⟨L, U, hL, hU, h⟩ := moment_compact R i j
  exact ⟨L, U, by rw [uIcc_of_le hU]; exact fun t ht => hL.trans_le ht.1,
    fun p => by rw [h, intervalIntegral.integral_of_le hU, integral_Icc_eq_integral_Ioc]⟩

theorem moment_smooth (j) : ContDiff ℝ ∞ (moment R i j) := by
  obtain ⟨L, U, hL, _, h⟩ := moment_compact R i j
  rw [funext h]
  exact contDiff_iff_contDiffAt.mpr fun p =>
    contDiffAt_setIntegral_compact isCompact_Icc
      (fun t ht => density_smooth R i j p (hL.trans_le ht.1)) (by decide)

/-! ### Actual momentum -/

abbrev Valve := State × ℝ

def valve (a : ℝ) : Valve := ((a, 0), (R.shore i a).r.q 0)

/-- Profile at absolute momentum, from controls and instantaneous q. -/
def serve (x : Valve × ℝ) := keyed R i x.1.1 (x.2 / speed x.1.2)

theorem serve_ground (a z) :
    serve R i (valve R i a, z) = (R.shore i a).r.f 0 z := by
  change keyed R i (a, 0) (z / pitch R i a) = _
  rw [keyed_zero, ground, mul_div_cancel₀ _ (pitch_pos R i a).ne']

theorem serve_other {p : Valve} (h : 0 < p.2) {z} (hz : 0 < z) :
    serve R (!i) (p, 2*p.2/z) = serve R i (p, z) := by
  have hs := speed_pos h
  have e : (z / speed p.2)⁻¹ = 2*p.2/z / speed p.2 := by
    rw [inv_div, ← speed_sq h]
    field_simp
  unfold serve
  rw [← e, keyed_other R i p.1 (div_pos hz hs)]

theorem serve_moment {p : Valve} (h : 0 < p.2) (j) :
    Radial.moment j (fun z => serve R i (p, z)) = speed p.2 ^ j * moment R i j p.1 :=
  moment_scale (keyed R i p.1) (speed_pos h) j

theorem serve_smooth {x : Valve × ℝ} (h : 0 < x.1.2) :
    ContDiffAt ℝ ∞ (serve R i) x :=
  (keyed_smooth R i).contDiffAt.comp _ (contDiffAt_fst.fst.prodMk
    (contDiffAt_snd.div ((speed_smooth h).comp x (g := speed) contDiffAt_fst.snd)
      (speed_pos h).ne'))

/-- Gas variable with squared absolute momentum as argument. -/
def spray (x : Valve × ℝ) := serve R i (x.1, √x.2) / (√x.2)^2

theorem spray_cut : ∃ A > 0, ∃ B, ∀ x : Valve × ℝ, 0 < x.1.2 →
    spray R i x ≠ 0 → x.2 ∈ Icc (A * x.1.2) (B * x.1.2) := by
  obtain ⟨L, hL, U, h⟩ := keyed_support R i
  refine ⟨L^2 * 2, by positivity, U^2 * 2, fun x hx hs => ?_⟩
  have hv := speed_pos hx
  have hk : keyed R i x.1.1 (√x.2 / speed x.1.2) ≠ 0 :=
    fun e => hs (by rw [spray, serve, e, zero_div])
  obtain ⟨hl, hu⟩ := h _ _ hk
  rw [le_div_iff₀ hv] at hl
  rw [div_le_iff₀ hv] at hu
  have hpos := (mul_pos hL hv).trans_le hl
  have hl' := pow_le_pow_left₀ (mul_pos hL hv).le hl 2
  have hu' := pow_le_pow_left₀ hpos.le hu 2
  rw [mul_pow, speed_sq hx, ← mul_assoc, Real.sq_sqrt (Real.sqrt_pos.mp hpos).le] at hl' hu'
  exact ⟨hl', hu'⟩

theorem spray_smooth {x : Valve × ℝ} (h : 0 < x.1.2) :
    ContDiffAt ℝ ∞ (spray R i) x := by
  rcases lt_or_ge 0 x.2 with hz|hz
  · have c : ContDiffAt ℝ ∞ (fun y => √y.2) x := contDiffAt_snd.sqrt hz.ne'
    have cs := ContDiffAt.comp x (g := serve R i) (f := fun y => (y.1, √y.2))
      (serve_smooth R i h) (contDiffAt_fst.prodMk c)
    exact cs.div (c.pow 2) (pow_ne_zero _ (Real.sqrt_pos.mpr hz).ne')
  · obtain ⟨A, hA, _, hh⟩ := spray_cut R i
    have e : ∀ᶠ y in 𝓝 x, y.2 < A * y.1.2 :=
      continuousAt_snd.eventually_lt (continuousAt_const.mul continuousAt_fst.snd)
        (hz.trans_lt (mul_pos hA h))
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [e, continuousAt_fst.snd.eventually (lt_mem_nhds h)] with y hy hq
    exact not_ne_iff.mp fun hn => hy.not_ge (hh y hq hn).1

end

/-!
## Seam constraint

Write `p`, `po` for the P-control on this and the other side;
`ρ` for R; `v = p + po = 1 + (log ρ)'`. With profile moments
`m` (including a factor `ρ²`) the construction is:

* `A' = v * A - src` where
  `src = v * (1 - m(0)) - p * m(-2) - po * m(2)`.
* Solve for l and q using `A = 2*l*p` and `q*l = po`.
* `cp(j) = B - m(j)/2` with `B = (1 - 2*A - m(0))/2`.
* Solve for k using `p' = -k*p - p² - q*cp(2)`.

Then `l' = k*l - po*l - cp(-2)`. This gives the seam
equations and matching.
-/

structure Beat (_R : Run) where
  p : Bool → ℝ
  dp : Bool → ℝ
  ρ : ℝ
  state : State

structure Knot (R : Run) extends Beat R where
  A : ℝ

variable {R : Run}

namespace Beat
variable (b : Beat R)

def v := b.p false + b.p true

theorem sum (i) : b.p i + b.p (!i) = b.v := by
  cases i
  · rfl
  · exact add_comm ..

def m (i : Bool) (j : ℤ) := b.ρ ^ 2 * moment R i j b.state

theorem m_other (i j) : b.m (!i) j = b.m i (-j) := by
  rw [m, m, moment_other]

def c := b.m false 0

theorem c_eq (i) : b.c = b.m i 0 := by
  cases i
  · rfl
  · exact b.m_other true 0

def src :=
  b.v * (1 - b.c) - b.p false * b.m false (-2) - b.p true * b.m false 2

theorem src_eq (i) :
    b.src = b.v * (1 - b.c) - b.p i * b.m i (-2) - b.p (!i) * b.m i 2 := by
  cases i
  · rfl
  unfold src
  rw [show false = (!true) from rfl, m_other, m_other, neg_neg, sub_right_comm]

end Beat

namespace Knot
variable (x : Knot R)

def q := 2 * x.p false * x.p true / x.A

def outlet : Valve := (x.state, x.q)

def l (i : Bool) := x.A / (2 * x.p i)

def B := (1 - 2 * x.A - x.c)/2

def cp (i : Bool) (j : ℤ) := x.B - x.m i j / 2

def k (i : Bool) := (-x.dp i - x.p i ^ 2 - x.q * x.cp i 2) / x.p i

theorem cp_other (i j) : x.cp (!i) j = x.cp i (-j) := by
  rw [cp, cp, Beat.m_other]

/-- Target derivative of l. -/
def dl (i : Bool) := x.k i * x.l i - x.p (!i) * x.l i - x.cp i (-2)

def f (i : Bool) (z : ℝ) := serve R i (x.outlet, z)

def M (i : Bool) (j : ℤ) := x.ρ ^ 2 * Radial.moment j (x.f i)

/-- Open positivity conditions. -/
structure Good : Prop where
  A : 0 < x.A
  p : ∀ i, 0 < x.p i

namespace Good
variable {x} (h : x.Good)
include h

theorem q_pos : 0 < x.q :=
  div_pos (mul_pos (mul_pos zero_lt_two (h.p _)) (h.p _)) h.A

theorem l_pos (i) : 0 < x.l i :=
  div_pos h.A (mul_pos zero_lt_two (h.p _))

theorem amp (i) : 2 * x.l i * x.p i = x.A := by
  have := h.p i
  rw [l]
  field_simp

theorem po (i) : x.q * x.l i = x.p (!i) := by
  have ha := h.A
  have hp := h.p i
  rw [q, l]
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> field_simp

theorem cost (i) : x.k i * x.p i = -x.dp i - x.p i ^ 2 - x.q * x.cp i 2 :=
  div_mul_cancel₀ _ (h.p _).ne'

theorem dp_rhs (i) :
    x.dp i = -x.k i * x.p i - x.p i ^ 2 - x.q * x.cp i 2 := by
  rw [neg_mul, h.cost]
  ring

/-- The seam A equation amounts to the desired l derivative. -/
theorem balance (i) :
    x.v * x.A - x.src = 2 * x.dl i * x.p i + 2 * x.l i * x.dp i := by
  rw [x.toBeat.src_eq i, ← x.toBeat.sum i, h.dp_rhs i, dl, cp, cp, B,
    ← h.amp i, ← h.po i]
  ring

theorem moments (i j) : x.M i j = speed x.q ^ j * x.m i j := by
  rw [M, Beat.m]
  have e := serve_moment R i (p := x.outlet) h.q_pos j
  unfold f
  rw [e, mul_left_comm]
  rfl

theorem c_id (i) : x.c = x.M i 0 := by
  rw [h.moments, zpow_zero, one_mul, x.toBeat.c_eq i]

theorem B_id (i) :
    x.B = (1 - 2 * (2 * x.l i * x.p i) - x.M i 0)/2 := by
  rw [B, h.amp, h.c_id i]

theorem dP_eq (i) :
    x.dp i = -x.k i * x.p i - x.p i ^ 2 + x.M i 2 / 4 - x.q * x.B := by
  rw [h.dp_rhs, cp, h.moments, zpow_two, ← pow_two, speed_sq h.q_pos]
  ring

theorem dl_eq (i) :
    x.dl i = x.k i * x.l i - x.B - x.q * (x.l i ^ 2 - x.M i (-2)) := by
  rw [dl, cp, ← h.po i, h.moments, zpow_neg, zpow_two, ← pow_two, speed_sq h.q_pos]
  have := h.q_pos
  field_simp
  ring

/-- Derivative matching. -/
theorem k_match (i) :
    x.dp (!i) = (-(x.k i + x.k (!i)) * x.q) * x.l i + x.q * x.dl i := by
  rw [h.dp_rhs (!i), dl, cp_other, ← h.po i]
  ring

end Good

end Knot

/-! ### Moving seam -/

def assemble (i : Bool) (w : ℝ → Knot R) : Port where
  q s := (w s).q
  k s := (w s).k i
  R s := (w s).ρ
  l s := (w s).l i
  P s := (w s).p i
  feed sz := (w sz.1).f i sz.2

structure Binds (w : ℝ → Knot R) : Prop where
  good : ∀ s, (w s).Good
  dp : ∀ i s, HasDerivAt (fun t => (w t).p i) ((w s).dp i) s
  dρ : ∀ s, HasDerivAt (fun t => (w t).ρ) (((w s).v - 1) * (w s).ρ) s
  dA : ∀ s, HasDerivAt (fun t => (w t).A) ((w s).v * (w s).A - (w s).src) s

namespace Binds

private theorem implicitDiv {s : ℝ} {f g k : ℝ → ℝ} {df dg : ℝ}
    (e : ∀ t, f t * g t = k t) (p : ∀ t, 0 < g t)
    (hg : HasDerivAt g dg s)
    (hk : HasDerivAt k (df * g s + f s * dg) s) :
    HasDerivAt f df s := by
  have eq : f = k / g :=
    funext fun t => (eq_div_iff (p t).ne').mpr (e t)
  have d := hk.div hg (p s).ne'
  have he : ((df * g s + f s * dg) * g s - k s * dg) / g s ^ 2 = df := by
    rw [← e, div_eq_iff (pow_ne_zero _ (p s).ne')]
    ring
  rwa [he, ← eq] at d

variable {w : ℝ → Knot R} (h : Binds w) (i : Bool) (s : ℝ)
include h

theorem dl : HasDerivAt (fun t => (w t).l i) ((w s).dl i) s := by
  apply implicitDiv (g := fun t => 2 * (w t).p i) (k := fun t => (w t).A)
    _ _ ((h.dp i s).const_mul 2)
  · have e : (w s).v * (w s).A - (w s).src =
        (w s).dl i * (2 * (w s).p i) + (w s).l i * (2 * (w s).dp i) := by
      rw [(h.good s).balance i]
      ring
    rw [← e]
    exact h.dA s
  · intro t
    rw [← (h.good t).amp i]
    ring
  · exact fun t => mul_pos zero_lt_two ((h.good t).p i)

theorem dq : HasDerivAt (assemble i w).q
    (-((w s).k i + (w s).k (!i)) * (w s).q) s := by
  change HasDerivAt (fun t => (w t).q) _ _
  apply implicitDiv (k := fun t => (w t).p (!i))
    (fun t => (h.good t).po i) (fun t => (h.good t).l_pos i) (h.dl i s)
  rw [← (h.good s).k_match]
  exact h.dp _ s

theorem matching : (assemble i w).Match (assemble (!i) w) s where
  q := rfl
  R := rfl
  k := by
    rw [(h.dq i s).deriv, neg_mul, neg_neg]
    exact (mul_div_cancel_right₀ _ (h.good s).q_pos.ne').symm
  l := by
    have hp := (h.good s).po (!i)
    rw [Bool.not_not] at hp
    exact (eq_div_iff (h.good s).q_pos.ne').mpr ((mul_comm ..).trans hp)
  feed _ hz := serve_other R i (p := (w s).outlet) (h.good s).q_pos hz

open Finish

theorem regular {n : ℕ}
    (hq : BoundedJet n (assemble i w).q)
    (hk : BoundedJet n (assemble i w).k)
    (hr : BoundedJet n (assemble i w).R)
    (hl : BoundedJet n (assemble i w).l)
    (hp : BoundedJet n (assemble i w).P)
    (hf : ContDiff ℝ 1 (assemble i w).feed)
    (hg : BoundedJet n (assemble i w).gas)
    (hn : ∀ s t, 0 ≤ keyed R i (w s).state t) :
    (assemble i w).Regular n where
  pos t := (h.good t).q_pos
  q := hq
  k := hk
  R := hr
  l := hl
  P := hp
  feed := hf
  gas := hg
  nonneg t z _ := hn t (z / speed (w t).q)
  dR t := by
    have d := h.dρ t
    rw [← (w t).toBeat.sum i, ← (h.good t).po i, add_sub_right_comm] at d
    exact d
  dl t := by
    have d := h.dl i t
    rw [(h.good t).dl_eq, (h.good t).B_id i] at d
    exact d
  dP t := by
    have d := h.dp i t
    rw [(h.good t).dP_eq, (h.good t).B_id i] at d
    exact d

end Binds

/-! ### Frozen seam -/

private theorem shore_po (s : Shore) : s.r.q 0 * s.r.l 0 = s.other.r.P 0 := by
  rw [s.other_P, Radial.P, sub_sub_cancel]

variable (R) (a : ℝ)

def fixed : Knot R where
  p i := (R.shore i a).r.P 0
  dp _ := 0
  ρ := 1
  state := (a, 0)
  A := (R.shore false a).r.A 0

private theorem frozen (i) : (R.shore i a).r.FrozenAt 0 :=
  (R.shore i a).frozen (R.shore i a).zero_mem

theorem fixed_good : (fixed R a).Good where
  A := mul_pos (mul_pos zero_lt_two (frozen R a false).l_pos) (frozen R a false).P_pos
  p i := (frozen R a i).P_pos

theorem fixed_v : (fixed R a).v = 1 := by
  let s := R.shore false a
  change s.r.P 0 + s.other.r.P 0 = 1
  rw [s.other_P, add_sub_cancel]

theorem fixed_q (i) : (fixed R a).q = (R.shore i a).r.q 0 := by
  let s := R.shore false a
  have h : (fixed R a).q = s.r.q 0 := by
    apply (div_eq_iff (fixed_good R a).A.ne').mpr
    change 2 * s.r.P 0 * s.other.r.P 0 = _ * (2 * s.r.l 0 * s.r.P 0)
    rw [← shore_po]
    ring
  cases i
  · exact h
  · exact h.trans s.other_q.symm

variable (i : Bool)

theorem fixed_l : (fixed R a).l i = (R.shore i a).r.l 0 := by
  apply mul_left_cancel₀ (fixed_good R a).q_pos.ne'
  rw [(fixed_good R a).po i, fixed_q R a i, shore_po]
  rfl

theorem fixed_valve : (fixed R a).outlet = valve R i a := Prod.ext rfl (fixed_q R a i)

theorem fixed_f : (fixed R a).f i = (R.shore i a).r.f 0 := by
  ext z
  rw [Knot.f, fixed_valve R a i, serve_ground]

private theorem fixed_M (j) :
    (fixed R a).M i j =
    (R.shore i a).r.R 0 ^ 2 * Radial.moment j ((R.shore i a).r.f 0) := by
  rw [Knot.M, fixed_f, (R.shore i a).R_seam]
  rfl

private theorem fixed_B :
    (fixed R a).B = (1 - 2 * (R.shore i a).r.A 0 - (R.shore i a).r.C 0)/2 := by
  rw [(fixed_good R a).B_id i, fixed_M, fixed_l]
  rfl

theorem fixed_k : (fixed R a).k i = (R.shore i a).r.k 0 := by
  let r := (R.shore i a).r
  have e := (fixed_good R a).dP_eq i
  rw [fixed_q R a i, fixed_M] at e
  change 0 = -(fixed R a).k i * r.P 0 - r.P 0 ^ 2 + r.U 0 / 4 - r.q 0 * (fixed R a).B at e
  have f : r.q 0 * (fixed R a).B + r.k 0 * r.P 0 + r.P 0 ^ 2 - r.U 0 / 4 = 0 := by
    rw [fixed_B R a i]
    exact (frozen R a i).constraint
  apply mul_right_cancel₀ (show r.P 0 ≠ 0 from (frozen R a i).P_pos.ne')
  change _ = r.k 0 * r.P 0
  rw [neg_mul] at e
  linarith only [e, f]

private theorem fixed_dl : (fixed R a).dl i = 0 := by
  rw [(fixed_good R a).dl_eq, fixed_l, fixed_M, fixed_k, fixed_q R a i, fixed_B R a i]
  have hz := frozen R a i
  have d := (hz.dq.mul (hz.dl_off (R.shore i a).q_seam.ne')).const_sub 1
  rw [hz.dP.unique d, neg_mul]
  unfold Radial.D
  ring

theorem fixed_A : (fixed R a).A = (fixed R a).src := by
  have e := (fixed_good R a).balance false
  rw [fixed_v, fixed_dl, show (fixed R a).dp false = 0 from rfl] at e
  simpa only [one_mul, mul_zero, zero_mul, add_zero, sub_eq_zero] using e

end

section
open Ultra.Extensions

open Filter Topology Set MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed Swift

open Ultra Finish

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Window jets -/

structure Temper (n : ℕ) (f : Hy (E → G)) (x : Hy E) : Prop where
  cd : Ev (ContDiffAt ℝ n f x)
  bound : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≲ 1

namespace Temper
variable {n : ℕ} {f : Hy (E → G)} {x u : Hy E}

theorem of_at {y : E} {g : E → G} (h : At n f g y) (hx : x ⇢ y) : Temper n f x where
  cd := (eventually_prod_near (fun t => ContDiffAt ℝ n f t)).mp
    (h.eventually_contDiffAt le_rfl (by simp)) x hx
  bound i hi := ((tendsto_prod_near (iteratedFDeriv ℝ i f) _).mp
    (h.tendsto_jet i (by exact_mod_cast hi)) x hx).bV

theorem unshift (h : Temper n (fun t => f (u+t)) x) : Temper n f (u+x) where
  cd := filter_all _ => by
    have e : -u + (u+x) = x := neg_add_cancel_left _ _
    have c := ¡h.cd
    rw [← e] at c
    simpa only [Function.comp_def, add_neg_cancel_left] using
      c.comp (u+x) (f := fun t => -u+t) (contDiffAt_const.add contDiffAt_id)
  bound i hi := by simpa only [iteratedFDeriv_comp_add_left] using h.bound i hi

theorem vanish (h : Ev (f =ᶠ[𝓝 x] 0)) : Temper n f x where
  cd := filter_all _ => contDiffAt_const.congr_of_eventuallyEq ¡h
  bound i _ := (Bound.zero).congr (filter_all _ => by
    rw [((¡h).iteratedFDeriv ℝ i).eq_of_nhds]
    simp) (filter_all _ => rfl)

theorem global_cd (h : ∀ t : Hy E, Temper n f t) : Ev (ContDiff ℝ n f) := by
  simp only [contDiff_iff_contDiffAt]
  exact ev_forall.mpr fun t => (h t).cd

theorem bounded {g : Hy (E → ℝ)} (h : ∀ t : Hy E, Temper n g t) : Ev (BoundedJet n g) := by
  obtain ⟨M, hM⟩ := exists_near (atTop (α := ℝ))
  have e : Ev (∀ i ≤ n, ∀ t, ‖iteratedFDeriv ℝ i g t‖ ≤ M) := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun i hi => ev_forall.mpr fun t => ?_
    obtain ⟨C, hC⟩ := bound_one_iff.mp ((h t).bound i hi)
    simp only [abs_norm] at hC
    exact filter_all _ => (¡hC).trans ¡(hM.ev (eventually_ge_atTop C))
  exact filter_all _ => ⟨¡(global_cd h), M, ¡e⟩

end Temper

/-! ## Test and causality calculus -/

variable {F : Frame}

def N (F : Frame) := F.n + 3

def Agrees (x y : F.Path) (s : ℝ) : Prop :=
  ∀ t, s ≤ t → (x t).1 = (y t).1 ∧ (x t).2.1 = (y t).2.1

lemma Agrees.tail {x y : F.Path} {s t : ℝ} (e : Agrees x y s) (ht : s ≤ t) : Agrees x y t :=
  fun _ hu => e _ (ht.trans hu)

def Causal {A : Type} (f : F.Path → ℝ → A) : Prop :=
  ∀ ⦃x y : Hy F.Path⦄, F.scene.good x → F.scene.good y →
    Ev (∀ s, Agrees x y s → f x s = f y s)

/-- Output meets fan tests, has steady profile at full order,
and depends at a time only on external controls on the future ray. -/
structure Safe (L : Lens F.scene) (f : F.Path → ℝ → E) (g : ℝ → E) : Prop where
  glow : L.Glows f g
  gleam : Lens.Gleams F.scene (N F) f g
  causal : Causal f

variable {L : Lens F.scene} {f : F.Path → ℝ → E} {g : ℝ → E}

namespace Safe

theorem temper (h : Safe L f g) {x : Hy F.Path} (hx : F.scene.good x) (s : Hy ℝ) :
    Temper (N F) (f x) s := by
  obtain ⟨_, m⟩ := Scene.cover hx s
  simpa only [add_zero] using (Temper.of_at (h.gleam m 0) (.const _)).unshift

theorem cd (h : Safe L f g) {x : Hy F.Path} (hx : F.scene.good x) :
    Ev (ContDiff ℝ (N F) (f x)) := Temper.global_cd (h.temper hx)

theorem cont (h : Safe L f g) (x : Hy F.Path) (hx : F.scene.good x) :
    Ev (Continuous (f x)) := (h.cd hx).mono fun c => c.continuous

theorem retarget (h : Safe L f g) {g' : ℝ → E} (e : ∀ a, g a = g' a) : Safe L f g' :=
  funext e ▸ h

theorem const (a : E) : Safe L (fun _ _ => a) (fun _ => a) where
  glow := by intro _ _ _ _ _; exact .const _
  gleam := by intro _ _ _ _ _; exact tendsCAt_fixed
  causal := fun _ _ _ _ => filter_all _ => fun _ _ => rfl

theorem pair (h : Safe L f g) {q : F.Path → ℝ → G} {r} (k : Safe L q r) :
    Safe L (fun x t => (f x t, q x t)) (fun a => (g a, r a)) where
  glow := by intro _ p _ t ht; exact (h.glow p t ht).pair (k.glow p t ht)
  gleam := by intro _ _ _ m t; exact (h.gleam m t).prodMk (k.gleam m t)
  causal := fun _ _ hx hy => filter_all _ => fun s e =>
    Prod.ext ((¡(h.causal hx hy)) s e) ((¡(k.causal hx hy)) s e)

theorem map (h : Safe L f g) {r : E → G} (hr : ∀ a, ContDiffAt ℝ ∞ r (g a)) :
    Safe L (fun x t => r (f x t)) (fun a => r (g a)) where
  glow := by intro _ p _ t ht; exact (h.glow p t ht).map ((hr _).of_le (by simp))
  gleam := by
    intro _ _ _ m t
    exact (h.gleam m t).post ((hr _).of_le (WithTop.coe_le_coe.mpr le_top))
  causal := fun _ _ hx hy => filter_all _ => fun s e => congrArg _ ((¡(h.causal hx hy)) s e)

variable {u v : F.Path → ℝ → ℝ} {a b : ℝ → ℝ}

theorem neg (h : Safe L u a) : Safe L (fun x t => -u x t) (fun r => -a r) :=
  h.map (fun _ => contDiffAt_id.neg)

theorem pow (h : Safe L u a) (n : ℕ) :
    Safe L (fun x t => u x t ^ n) (fun r => a r ^ n) :=
  h.map (fun _ => contDiffAt_id.pow n)

theorem add (h : Safe L u a) (k : Safe L v b) :
    Safe L (fun x t => u x t + v x t) (fun r => a r + b r) :=
  (h.pair k).map (fun _ => contDiffAt_fst.add contDiffAt_snd)

theorem sub (h : Safe L u a) (k : Safe L v b) :
    Safe L (fun x t => u x t - v x t) (fun r => a r - b r) :=
  (h.pair k).map (fun _ => contDiffAt_fst.sub contDiffAt_snd)

theorem mul (h : Safe L u a) (k : Safe L v b) :
    Safe L (fun x t => u x t * v x t) (fun r => a r * b r) :=
  (h.pair k).map (fun _ => contDiffAt_fst.mul contDiffAt_snd)

theorem div (h : Safe L u a) (k : Safe L v b) (hb : ∀ r, b r ≠ 0) :
    Safe L (fun x t => u x t / v x t) (fun r => a r / b r) :=
  (h.pair k).map (fun _ => contDiffAt_fst.div contDiffAt_snd (hb _))

theorem bounded (h : Safe L u a) {x : Hy F.Path} (hx : F.scene.good x) :
    Ev (BoundedJet (N F) (u x)) := Temper.bounded (h.temper hx)

theorem c_small : F.scene.c ∈ Ioo 0 (1/2) :=
  ⟨F.c_pos, F.cheap.trans_lt (by norm_num)⟩

theorem backHyp (h : Safe L u (fun _ => 1)) (k : Safe L v b) :
    L.BackHyp u (fun _ => 1) v b (fun x => back (u x) (v x)) :=
  k.glow.plays.backHyp F.c_pos h.glow.plays
    (fun _ _ => (lt_div_iff₀' zero_lt_two).mp c_small.2) k.cont h.cont

theorem solve (h : Safe L u (fun _ => 1)) (k : Safe L v b) :
    Safe L (fun x => back (u x) (v x)) b := by
  have H := h.backHyp k
  refine retarget ⟨H.glows, ?_, ?_⟩ (fun _ => by simp)
  · intro _ _ _ m t
    exact (H.gleams h.gleam k.gleam m t).of_le (by exact_mod_cast Nat.le_succ _)
  · intro _ _ hx hy
    filter_upwards [H.result _ hx, H.result _ hy, H.coef.lower_real H.ratio hx,
      h.causal hx hy, k.causal hx hy] with _ b₁ b₂ low e₁ e₂ s e
    exact b₁.causal b₂ (mul_pos zero_lt_two F.c_pos) low
      (fun t ht => ⟨e₁ t (e.tail ht), e₂ t (e.tail ht)⟩)

end Safe

structure Source (L : Lens F.scene) (f : F.Path → ℝ → E) (g : ℝ → E) : Prop where
  plays : L.Plays f g
  cont : ∀ x : Hy F.Path, F.scene.good x → Ev (Continuous (f x))
  causal : Causal f

/-- Layers 0, 1, 2 let us take two derivatives with room to spare. -/
def layer (j : ℕ) (f : F.Path → ℝ → E) (x : F.Path) := smooth (N F + j) (f x)

namespace Source

theorem map (h : Source L f g) {r : E → G} (hr : ContDiff ℝ 1 r) :
    Source L (fun x t => r (f x t)) (fun a => r (g a)) where
  plays := by intro _ p t ht; exact (h.plays p t ht).map hr.contDiffAt
  cont _ hx := (h.cont _ hx).mono fun c => hr.continuous.comp c
  causal := fun _ _ hx hy => filter_all _ => fun s e => congrArg r ((¡(h.causal hx hy)) s e)

theorem signal (h : Source L f g) {x : Hy F.Path} (hx : F.scene.good x) :
    Ev (Signal (f x)) := h.plays.signal hx (h.cont x hx)

variable [CompleteSpace E]

theorem safe (h : Source L f g) (j : ℕ) : Safe L (layer j f) g where
  glow := by
    cases j
    · exact h.plays.polished h.cont Safe.c_small (F.n+2)
    · exact h.plays.polished h.cont Safe.c_small _
  gleam := by
    intro _ _ _ m t
    exact (h.plays.gleams_polish h.cont Safe.c_small (N F + j) m t).of_le
      (by exact_mod_cast Nat.le_add_right ..)
  causal := by
    intro _ _ hx hy
    filter_upwards [h.signal hx, h.signal hy, h.causal hx hy] with _ a b c s e
    exact a.smooth_causal b (fun t ht => c t (e.tail ht)) _ s le_rfl

theorem deriv (h : Source L f g) {x : Hy F.Path} (hx : F.scene.good x) :
    Ev (∀ j t, HasDerivAt (layer (j+1) f x)
      (layer (j+1) f x t - layer j f x t) t) := by
  filter_upwards [h.signal hx] with _ a j t
  have d := ((a.polish (N F + j)).avg_ok.deriv t)
  rw [one_smul] at d
  exact d

end Source

/-! ## Inputs and profile controls -/

abbrev Pad := ℝ × ℝ × ℝ

def pad (x : F.Path) (s : ℝ) : Pad := ((x s).1, (x s).2.1.1)

/-! The pad of scalar inputs reads out the selector; raw change of
log R; raw change of tilt from the frozen profile, on side false.
Other controls are dictionary keys. -/

def sel (x : F.Path) (s : ℝ) := (pad x s).1
def stretch (x : F.Path) (s : ℝ) := (pad x s).2.1
def tilt (x : F.Path) (s : ℝ) := (pad x s).2.2
def st (x : F.Path) (s : ℝ) := (F.shore false (sel x s)).r.P 0

def keys (x : F.Path) (s : ℝ) : Keys.Z := (x s).2.1.2

/-- Profile controls after polishing. -/
def state (x : F.Path) (s : ℝ) : State := (layer 2 sel x s, layer 2 keys x s)

theorem pad_cont (x : Hy F.Path) (hx : F.scene.good x) : Ev (Continuous (pad x)) :=
  (Base.Good.cont hx).mono fun c => c.fst.prodMk c.snd.fst.fst

theorem pad_causal : Causal (F := F) pad := by
  intro _ _ _ _
  exact filter_all _ => fun s e =>
    Prod.ext (e s le_rfl).1 (congrArg Prod.fst (e s le_rfl).2)

theorem pad_raw : Source F.base.raw pad (fun a => (a, 0, 0)) where
  cont := pad_cont
  causal := pad_causal
  plays := by
    intro _ p t ht
    have h := F.base.raw_plays p t ht
    exact h.fst.pair h.snd.fst.fst

theorem keys_raw : Source F.base.raw keys (fun _ => 0) where
  cont _ hx := (Base.Good.cont hx).mono fun c => c.snd.fst.snd
  causal := by
    intro _ _ _ _
    exact filter_all _ => fun s e => congrArg Prod.snd (e s le_rfl).2
  plays := by
    intro _ p t ht
    exact (F.base.raw_plays p t ht).snd.fst.snd

theorem state_raw : Safe F.base.raw state (fun a => (a, 0)) :=
  ((pad_raw.map contDiff_fst).safe 2).pair (keys_raw.safe 2)

/-! ## Eye tests -/

/-- A profile test with time offset `t` and normalized momentum `z`, also
allowing the latter to vary between the two samples of each lane. -/
def Photo (i : Bool) (P : Panel F.scene) : Prop :=
  ∀ {u} (t : Hy (Tri → ℝ)), (∀ j : Tri, t j ⇢ u) →
    ∀ {v} (z : Hy (Tri → Bool → ℝ)), P.Lit v z →
      P.Lit (ground F.toRun i P.a v)
        (fun j b => keyed F.toRun i (state (P.u j b) (P.s j + t j)) (z j b))

structure Seeing (i : Bool) (P : Panel F.scene) : Prop where
  sight : ∀ t : Hy ℝ, t ≲ 1 →
    P.Lit ((P.a, 0, 0), F.arc i P.a)
      (fun j b => (pad (P.u j b) (P.s j+t), F.bulk i (P.u j b) (P.s j+t)))
  photo : Photo i P

theorem seeing_raw (i : Bool) (P : Panel F.scene) (p : F.base.raw.Fits P) : Seeing i P where
  sight t ht := by
    refine (pad_raw.plays p t ht).pair ?_
    have h := (F.base.raw_plays p t ht).snd.snd
    cases i
    · exact h.fst
    · exact h.snd
  photo := by
    intro u t ht v z hz
    rw [← keyed_zero]
    exact ((state_raw.glow p t ht).pair hz).map
      (((keyed_smooth F.toRun i).of_le (by simp)).contDiffAt)

theorem fits_flat (P : Panel F.scene) (hw : P.w = 0)
    (e : ∀ j : Tri, Ev (P.u j true = P.u j false)) :
    F.base.raw.Fits P where
  test := F.base.raw.flat P hw e
  future j t _ _ := by
    obtain ⟨a, h⟩ := Scene.cover (P.mark j false).good t
    have h' : F.scene.Mark (P.u j true) t a :=
      Base.mark_at h.mem (P.mark j true).good
        ((Base.eval0 h).congr (filter_all _ => congrFun (¡(e j)).symm t))
    exact ⟨a, by rintro (_|_); exact h; exact h',
      F.base.raw.flat _ rfl (fun _ => e j)⟩

def lens (F : Frame) (i : Bool) : Lens F.scene where
  test := Seeing i
  flat P hw e := seeing_raw i P (fits_flat P hw e)

variable (i : Bool)

theorem see {P : Panel F.scene} (p : (lens F i).Fits P) : Seeing i P := p.test

theorem raw_lens (P : Panel F.scene) (p : F.base.raw.Fits P) : (lens F i).Fits P :=
  p.widen (seeing_raw i)

theorem plays_bulk : (lens F i).Plays (F.bulk i) (F.arc i) := by
  intro _ p t ht
  exact ((see i p).sight t ht).snd

theorem pad_source : Source (lens F i) pad (fun a => (a, 0, 0)) where
  cont := pad_cont
  causal := pad_causal
  plays := by intro _ p t ht; exact ((see i p).sight t ht).fst

theorem stretch_source : Source (lens F i) stretch (fun _ => 0) :=
  (pad_source i).map contDiff_snd.fst

theorem tilt_source : Source (lens F i) tilt (fun _ => 0) :=
  (pad_source i).map contDiff_snd.snd

theorem st_source : Source (lens F i) st (fun a => (F.shore false a).r.P 0) :=
  ((pad_source i).map contDiff_fst).map ((F.P false).of_le (by simp))

/-- The profile test controls the moments. -/
theorem safe_moment (k : ℤ) :
    Safe (lens F i) (fun x t => moment F.toRun i k (state x t))
      (fun a => moment F.toRun i k (a, 0)) := by
  have h := state_raw.map (F := F) (fun _ => (moment_smooth F.toRun i k).contDiffAt)
  refine ⟨?_, h.gleam, h.causal⟩
  intro P p u t ht
  obtain ⟨A, B, hAB, e⟩ := moment_integral F.toRun i k
  simp only [e]
  have c := fun q => density_continuous F.toRun i k q hAB
  refine Fan.Lit.integral
    (f := fun j b => density F.toRun i k (state (P.u j b) (P.s j + t j)))
    (fun _ _ => filter_all _ => (c _).intervalIntegrable) (c _) ?_
  intro v hv z _ hz
  have g : P.Lit v (fun _ _ => z) := .flat (fun _ => hz)
  have d := (see i p).photo t ht _ g
  rw [← keyed_zero] at d
  exact (d.pair g).map ((kernel_smooth k (hAB hv)).of_le (by simp))

/-! ## Beat design -/

/-- Logs of R (layer j). -/
def w (j : ℕ) (x : F.Path) := layer j stretch x

/-- Target `v-1`, the derivative of log R (layer j+1). -/
def dw (j : ℕ) (x : F.Path) (s : ℝ) := w (j+1) x s - w j x s

/-- Target p (layer j, false side). -/
def leadP (j : ℕ) (x : F.Path) (s : ℝ) := layer j st x s + layer j tilt x s

def beat (x : F.Path) (s : ℝ) : Beat F.toRun where
  p
    | false => leadP 2 x s
    | true => 1 + dw 1 x s - leadP 2 x s
  dp
    | false => leadP 2 x s - leadP 1 x s
    | true => dw 1 x s - dw 0 x s - (leadP 2 x s - leadP 1 x s)
  ρ := Real.exp (w 2 x s)
  state := state x s

theorem beat_v (x : F.Path) (s : ℝ) : (beat x s).v = 1 + dw 1 x s :=
  add_sub_cancel ..

/-- Full seam state, solving for A. -/
def knot (x : F.Path) (s : ℝ) : Knot F.toRun where
  toBeat := beat x s
  A := back (fun t => (beat x t).v) (fun t => (beat x t).src) s

/-- The proposed harness. -/
def make (F : Frame) : Harness F where
  port j x := assemble j (knot x)
  eye := lens F

section
variable (F)

/-- Safe instantaneous scalar observable. -/
abbrev Holds (r : Knot F.toRun → ℝ) :=
  Safe (lens F i) (fun x s => r (knot x s)) (fun a => r (fixed F.toRun a))

theorem safe_w (j) : Safe (lens F i) (w j) (fun _ => 0) := (stretch_source i).safe j

theorem safe_dw (j) : Safe (lens F i) (dw j) (fun _ => 0) :=
  ((safe_w F i (j+1)).sub (safe_w F i j)).retarget (fun _ => sub_self _)

theorem safe_lead (j) : Safe (lens F i) (leadP j) (fun a => (F.shore false a).r.P 0) :=
  (((st_source (F := F) i).safe j).add ((tilt_source i).safe j)).retarget (fun _ => add_zero _)

theorem safe_rho : Holds F i (fun z => z.ρ) :=
  ((safe_w F i 2).map (fun _ => Real.contDiff_exp.contDiffAt)).retarget (fun _ => Real.exp_zero)

theorem safe_p (j) : Holds F i (fun z => z.p j) := by
  cases j
  · exact safe_lead F i 2
  · refine (((Safe.const 1).add (safe_dw F i 1)).sub (safe_lead F i 2)).retarget (fun a => ?_)
    rw [add_zero]
    exact (F.shore false a).other_P.symm

theorem safe_dp (j) : Holds F i (fun z => z.dp j) := by
  have p := (safe_lead F i 2).sub (safe_lead F i 1)
  cases j
  · exact p.retarget (fun _ => sub_self _)
  · exact (((safe_dw F i 1).sub (safe_dw F i 0)).sub p).retarget
      (fun _ => by rw [sub_self, sub_self, sub_self]; rfl)

theorem safe_v : Holds F i (fun z => z.v) :=
  (safe_p F i false).add (safe_p F i true)

theorem safe_v_one : Safe (lens F i) (fun x t => (beat x t).v) (fun _ => 1) :=
  (safe_v F i).retarget (fixed_v F.toRun)

theorem safe_m (k) : Holds F i (fun z => z.m i k) :=
  ((safe_rho F i).pow 2).mul (safe_moment i k)

theorem safe_c : Holds F i (fun z => z.c) := by
  simp only [Beat.c_eq _ i]
  exact safe_m F i 0

theorem safe_src : Holds F i (fun z => z.src) := by
  simp only [Beat.src_eq _ i]
  exact (((safe_v F i).mul ((Safe.const 1).sub (safe_c F i))).sub
    ((safe_p F i i).mul (safe_m F i (-2)))).sub ((safe_p F i (!i)).mul (safe_m F i 2))

theorem safe_A : Holds F i Knot.A :=
  ((safe_v_one F i).solve (safe_src F i)).retarget (fun _ => (fixed_A ..).symm)

theorem safe_l : Holds F i (fun z => z.l i) :=
  (safe_A F i).div ((Safe.const 2).mul (safe_p F i i))
    (fun a => (mul_pos zero_lt_two ((fixed_good F.toRun a).p i)).ne')

theorem safe_q : Holds F i Knot.q :=
  (((Safe.const 2).mul (safe_p F i false)).mul (safe_p F i true)).div (safe_A F i)
    (fun a => (fixed_good F.toRun a).A.ne')

theorem safe_B : Holds F i Knot.B :=
  (((Safe.const 1).sub ((Safe.const 2).mul (safe_A F i))).sub (safe_c F i)).div
    (Safe.const 2) (fun _ => two_ne_zero)

theorem safe_k : Holds F i (fun z => z.k i) := by
  have h := (safe_B F i).sub ((safe_m F i 2).div (Safe.const 2) (fun _ => two_ne_zero))
  have p := safe_p F i i
  exact (((safe_dp F i i).neg.sub (p.pow 2)).sub ((safe_q F i).mul h)).div p
    (fun a => ((fixed_good F.toRun a).p i).ne')

theorem outlet_gleam :
    Lens.Gleams F.scene (N F) (fun x t => (knot x t).outlet) (valve F.toRun i) := by
  intro x s a m t
  exact (state_raw.gleam m t).prodMk
    (((safe_q F i).retarget (fun a => fixed_q F.toRun a i)).gleam m t)

end

/-! ## Binding the seam -/

variable {x : Hy F.Path}

theorem knot_good (hx : F.scene.good x) (s : Hy ℝ) : Ev ((knot x s).Good) := by
  obtain ⟨a, h⟩ := Scene.cover hx s
  have g := fixed_good F.toRun a
  have pa := ((safe_A F false).glow.plays.lim h).ev (lt_mem_nhds g.A)
  have p (j) := ((safe_p F false j).glow.plays.lim h).ev (lt_mem_nhds (g.p j))
  filter_upwards [pa, p false, p true] with _ ha hf ht
  exact ⟨ha, by rintro (_|_) <;> assumption⟩

theorem binds (hx : F.scene.good x) : Ev (Binds (knot x)) := by
  have b := (safe_v_one F false).backHyp (safe_src F false)
  have g : Ev (∀ s, (knot x s).Good) := ev_forall.mpr (knot_good hx)
  filter_upwards [g, b.result x hx, (stretch_source false).deriv hx, (tilt_source false).deriv hx,
    (st_source false).deriv hx] with _ hg hb ht hp hs
  have d (j s) : HasDerivAt (w (j+1) x) (dw j x s) s := ht j s
  refine ⟨hg, ?_, ?_, hb.deriv⟩
  · intro j s
    have p : HasDerivAt (leadP 2 x) (leadP 2 x s - leadP 1 x s) s :=
      ((hs 1 s).add (hp 1 s)).congr_deriv (by rw [sub_add_sub_comm]; rfl)
    cases j
    · exact p
    · exact (((d 1 s).sub (d 0 s)).const_add 1).sub p
  · intro s
    change HasDerivAt _ (((beat x s).v - 1) * Real.exp (w 2 x s)) s
    rw [beat_v, add_sub_cancel_left, mul_comm]
    exact (d 1 s).exp

theorem agree {y : Hy F.Path} (hx : F.scene.good x) (hy : F.scene.good y) :
    Ev (∀ s, Agrees x y s → ((make F).port i x).Same ((make F).port i y) s) := by
  filter_upwards [(safe_q F i).causal hx hy, (safe_k F i).causal hx hy,
    (safe_rho F i).causal hx hy, (safe_l F i).causal hx hy, (safe_p F i i).causal hx hy,
    state_raw.causal hx hy] with _ q k r l p v s e
  refine ⟨q s e, k s e, r s e, l s e, p s e, fun z => ?_⟩
  have e' : (knot x s).outlet = (knot y s).outlet := Prod.ext (v s e) (q s e)
  exact congrArg (fun a => serve F.toRun i (a, z)) e'

theorem nonneg (hx : F.scene.good x) :
    Ev (∀ s t, 0 ≤ keyed F.toRun i (state x s) t) := by
  apply ev_forall.mpr
  intro s
  obtain ⟨a, m⟩ := Scene.cover hx s
  exact (state_raw.glow.plays.lim m).ev (keyed_nonneg F.toRun i a)

theorem empty (h : F.inner = false) (hx : F.scene.good x) :
    Ev (∀ s, (x s).1 = -1 → ∀ z, 0 < z → ((make F).port i x).feed (s, z) = 0) := by
  apply ev_forall.mpr
  intro s
  apply ev_imp.mpr
  intro hs
  obtain ⟨a, m⟩ := Scene.cover hx s
  have e : a = -1 := (Base.eval0 m).fst.unique ((Near.const _).congr (filter_all _ => (¡hs).symm))
  subst a
  have g := (state_raw.glow.plays.lim m).fst.ev_lt (Near.const 0) (by norm_num)
  exact filter_all _ => fun z _ =>
    keyed_empty F.toRun i h (p := state x s) (¡g).le (z / speed (knot x s).q)

/-! ## Feed regularity -/

lemma N_pos : 1 ≤ (N F : ℕ∞ω) := by exact_mod_cast (show 1 ≤ N F by unfold N; omega)
lemma N_fin : (N F : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

theorem smooth_feed {R : Run} {k : ℝ → Knot R} {n : ℕ∞ω} (hn : 1 ≤ n)
    (cd : ContDiff ℝ n (fun t => (k t).outlet)) (h : ∀ t, 0 < (k t).q) :
    ContDiff ℝ 1 (assemble i k).feed := by
  have ci := ((cd.of_le hn).fun_comp (contDiff_fst (F := ℝ))).prodMk contDiff_snd
  rw [show (assemble i k).feed = fun z => serve R i ((k z.1).outlet, z.2) from
    funext fun z => rfl]
  have hs : ContDiffOn ℝ 1 (serve R i) {x | 0 < x.1.2} :=
    fun x hx => ((serve_smooth R i hx).of_le (by simp)).contDiffWithinAt
  exact hs.comp_contDiff ci (fun z => h z.1)

theorem feed_cd (hx : F.scene.good x) :
    Ev (ContDiff ℝ 1 ((make F).port i x).feed) := by
  filter_upwards [binds hx, state_raw.cd hx, (safe_q F i).cd hx] with _ b c d
  have cd : ContDiff ℝ (N F) (fun t => (knot x t).outlet) := c.prodMk d
  exact smooth_feed i N_pos cd (fun t => (b.good t).q_pos)

variable {s : Hy ℝ} {a : ℝ}

theorem outlet_at (m : F.scene.Mark x s a) (p : ℝ × ℝ) :
    At (N F) (fun z => ((knot x (s+z.1)).outlet, z.2))
      (fun z => (valve F.toRun i a, z.2)) p :=
  (tendsCAt_fst.andThen (outlet_gleam F i m p.1)).prodMk tendsCAt_snd

theorem profile (m : F.scene.Mark x s a) (p : ℝ × ℝ) :
    At 1 (fun z => ((make F).port i x).feed (s+z.1, z.2))
      (fun z => (F.shore i a).r.f 0 z.2) p := by
  have h := serve_smooth F.toRun i (x := (valve F.toRun i a, p.2)) (F.shore i a).q_seam
  simp only [← serve_ground]
  exact ((outlet_at i m p).of_le N_pos).post (h.of_le (by simp))

theorem spray_at (m : F.scene.Mark x s a) (p : ℝ × ℝ) :
    At (N F) (fun z => ((make F).port i x).gas ((s, 0)+z))
      (fun z => spray F.toRun i (valve F.toRun i a, z.2)) p := by
  have h := spray_smooth F.toRun i (x := (valve F.toRun i a, p.2)) (F.shore i a).q_seam
  have e (b : ℝ) (z : ℝ × ℝ) : (b, (0:ℝ))+z = (b+z.1, z.2) := Prod.ext rfl (zero_add _)
  simp only [e]
  exact (outlet_at i m p).post (h.of_le N_fin)

theorem temper_spray (m : F.scene.Mark x s a) (z : Hy ℝ) :
    Temper (N F) ((make F).port i x).gas (s, z) := by
  obtain ⟨A, _, B, h⟩ := spray_cut F.toRun i
  by_cases hz : Ev (z ∈ Icc (A * (knot x s).q) (B * (knot x s).q))
  · have e := (safe_q F i).glow.plays.lim m
    obtain ⟨b, _, v⟩ := ((Near.const A).mul e).uIccS ((Near.const B).mul e)
      (hz.mono fun h => Icc_subset_uIcc h)
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using
      (Temper.of_at (spray_at i m (0, b)) ((Near.const 0).prodMk v)).unshift
  · apply Temper.vanish
    filter_upwards [ev_not.mpr hz, binds m.good, (safe_q F i).cont x m.good] with _ hz b c
    let S := {p : ℝ × ℝ | p.2 ∈ Icc (A * (knot x p.1).q) (B * (knot x p.1).q)}
    have hc : IsClosed S :=
      (isClosed_le (continuous_const.mul (c.comp continuous_fst)) continuous_snd).inter
        (isClosed_le continuous_snd (continuous_const.mul (c.comp continuous_fst)))
    filter_upwards [hc.isOpen_compl.mem_nhds hz] with p hp
    exact not_ne_iff.mp fun e => hp (h ((knot x p.1).outlet, p.2) (b.good p.1).q_pos e)

theorem spray_bounded (hx : F.scene.good x) :
    Ev (BoundedJet (N F) ((make F).port i x).gas) := by
  refine Temper.bounded (fun p => ?_)
  obtain ⟨_, m⟩ := Scene.cover hx p.1
  exact temper_spray i m p.2

/-! ## Export -/

theorem regular (hx : F.scene.good x) :
    Ev (((make F).port i x).Regular (N F) ∧
      ∀ s, ((make F).port i x).Match ((make F).port (!i) x) s) := by
  filter_upwards [binds hx, (safe_q F i).bounded hx, (safe_k F i).bounded hx,
    (safe_rho F i).bounded hx, (safe_l F i).bounded hx, (safe_p F i i).bounded hx,
    feed_cd i hx, spray_bounded i hx, nonneg i hx] with _ b q k r l p f g n
  exact ⟨b.regular i q k r l p f g n, b.matching i⟩

theorem q_glow : (lens F i).Glows (fun x s => (knot x s).q) (fun a => (F.shore i a).r.q 0) :=
  ((safe_q F i).retarget (fun a => fixed_q F.toRun a i)).glow

private theorem band_ground (R : Run) {b t} (ht : 0 < t)
    (h : ground R i b t ≠ 0) :
    |(pitch R i b * t)^2/2 - (R.shore i b).r.q 0| ≤ 2 * (pitch R i b * t) := by
  let r := R.shore i b
  have hp := mul_pos (pitch_pos R i b) ht
  have e := r.f_band r.zero_mem hp h
  rw [Sphere.Radial.energy, abs_div, abs_of_pos hp] at e
  exact (div_le_iff₀ hp).mp e

theorem marked (m : F.scene.Mark x s a) (z : Hy ℝ)
    (h : Ev (((make F).port i x).feed (s, z) ≠ 0)) :
    ∃ v, z ⇢ v ∧ 0 < v ∧ |v^2/2 - (F.shore i a).r.q 0| ≤ 2*v := by
  let t : Hy ℝ := z / speed (knot x s).q
  have g : Ev (ground F.toRun i (state x s).1 t ≠ 0) :=
    h.mono fun h' => keyed_ground F.toRun i (p := state x s) h'
  obtain ⟨L, hL, U, hU⟩ := ground_support F.toRun i
  have b : Ev (t ∈ Icc L U) := g.mono fun e => hU _ _ e
  obtain ⟨w, hw, n⟩ := isCompact_Icc.exists_near b
  have p := pitch_pos F.toRun i a
  refine ⟨_, ?_, mul_pos p (hL.trans_le hw.1), ?_⟩
  · have e := ((q_glow i).plays.lim m).map_nhds
      (speed_smooth (F.shore i a).q_seam).continuousAt
    exact (e.mul n).congr (filter_all _ => mul_div_cancel₀ _ ¡(e.ev (eventually_ne_nhds p.ne')))
  · have c := (state_raw.glow.plays.lim m).fst
    have d := (c.map_nhds (pitch_smooth F.toRun i).continuous.continuousAt).mul n
    have e := ((d.pow 2).div (.const 2) two_ne_zero).sub
      (c.map_nhds (F.q i).continuous.continuousAt)
    refine (e.map_nhds continuous_abs.continuousAt).le ((Near.const _).mul d) ?_
    exact filter_all _ => band_ground i F.toRun (hL.trans_le (¡b).1) ¡g

theorem feed_lit {P : Panel F.scene} (p : (lens F i).Fits P)
    (u z : Hy (Tri → ℝ)) (t v : ℝ)
    (hu : ∀ j : Tri, u j ⇢ t) (hz : ∀ j : Tri, z j ⇢ v) :
    P.Lit ((F.shore i P.a).r.f 0 v)
      (fun j b => ((make F).port i (P.u j b)).feed (P.s j + u j, z j)) := by
  have hp := (F.shore i P.a).q_seam
  have l := (q_glow i p u hu).map ((speed_smooth hp).of_le (by simp))
  have g := (see i p).photo u hu _ ((Fan.Lit.flat hz).div l (speed_pos hp).ne')
  rw [ground, pitch, mul_div_cancel₀ _ (speed_pos hp).ne'] at g
  exact g

theorem of_display (hd : ∀ m : ChannelMode F, ∃ r : m.Map,
    Display m.bench (lens F m.i) (m.proj r) ∧ (make F).Response m r) :
    (make F).Works where
  regular j _ hx := regular j hx
  empty h j _ hx := empty j h hx
  agree j _ _ hx hy := agree j hx hy
  raw := raw_lens
  bulk := plays_bulk
  q j := (q_glow j).plays
  k j := ((safe_k F j).retarget (fun a => fixed_k F.toRun a j)).glow.plays
  R j := (safe_rho F j).glow
  l j := ((safe_l F j).retarget (fun a => fixed_l F.toRun a j)).glow
  P j := (safe_p F j j).glow
  profile j _ _ _ m t z _ := profile j m (t, z)
  marked j _ _ _ m z _ := marked j m z
  feed j _ p u z t v hu hz _ := feed_lit j p u z t v hu hz
  display := hd

end

/-!
## Seam controls: mode tests

PRS I.D. Here we implement the remaining mode tests of the seam control
harness. The raw key sequences can produce, densely, any effective
continuous slot; the chosen lens works even as these sequences become
unbounded, testing effective inputs.
-/

open Filter Topology Set MeasureTheory
open scoped ContDiff FastInstances FastInstances.Normed Swift

open Ultra
open scoped BoundedContinuousFunction

variable {F : Frame} (m : ChannelMode F)

abbrev ZC := ℕ →ᵇ ℂ

def zView : View Keys.Z ZC := View.scalar.bounded ℕ

abbrev Fiber := ↥(Mode.slots (m.shore.p.rad m.i) m.shore.m)

/-! ## Producing slots with keys -/

def scale := pitch F.toRun m.i m.a

theorem scale_pos : 0 < scale m := pitch_pos ..

def weight (z : ℝ) := (m.shore.p.rad m.i).f m.shore.m z

theorem weight_eq (z) : m.shore.r.f 0 z = m.shore.o * weight m z := by
  rw [Shore.f, zero_add]
  rfl

theorem weight_ground (t) :
    ground F.toRun m.i m.a t = m.shore.o * weight m (scale m * t) :=
  weight_eq ..

theorem weight_nonneg (z) : 0 ≤ weight m z :=
  (m.shore.valid.frozen _ _ m.shore.m_dom).f_nonneg z

theorem weight_cont : Continuous (weight m) := by
  have e : weight m = fun z => (F.shore m.i m.a).r.f 0 z / m.shore.o :=
    funext fun z => (eq_div_iff m.shore.o_pos.ne').mpr
      ((mul_comm ..).trans (weight_eq m z).symm)
  rw [e]
  exact ((F.f m.i).continuous.comp (continuous_const.prodMk continuous_id)).div_const _

theorem weight_compact :
    ∃ K ⊆ Ioi (0 : ℝ), IsCompact K ∧ ∀ z, weight m z ≠ 0 → z ∈ K := by
  obtain ⟨L, hL, U, hU⟩ := ground_support F.toRun m.i
  refine ⟨(fun t => scale m * t) '' Icc L U, ?_, isCompact_Icc.image
    (continuous_const.mul continuous_id), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact mul_pos (scale_pos m) (hL.trans_le ht.1)
  · intro z hz
    have e := mul_div_cancel₀ z (scale_pos m).ne'
    refine ⟨_, hU m.a _ ?_, e⟩
    rw [weight_ground m, e]
    exact mul_ne_zero m.shore.o_pos.ne' hz

def keyAt (z : ℝ) := cue m.i (z / scale m)

theorem keyAt_cont : Continuous (keyAt m) :=
  (cue_smooth _).continuous.comp (continuous_id.div_const _)

theorem keyAt_inj : InjOn (keyAt m) (Ioi 0) := by
  intro x hx y hy h
  have p := scale_pos m
  have e := cue_inj m.i (show x / scale m ∈ Ioi 0 from div_pos hx p) (div_pos hy p) h
  exact (div_left_inj' p.ne').mp e

def pluckR (z : ℝ) : Module.Dual ℝ ZC :=
  weight m z • ((Keys.readout (keyAt m z)).comp zView.rp).toLinearMap

def pluck (z : ℝ) : Module.Dual ℂ ZC := (pluckR m z).extendRCLike

theorem pluck_re (z x) :
    (pluck m z x).re = weight m z * Keys.readout (keyAt m z) (zView.rp x) :=
  Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) (pluckR m z) x

theorem pluck_im (z x) :
    (pluck m z x).im = weight m z * Keys.readout (keyAt m z) (zView.ip x) := by
  rw [View.ip, ← pluck_re, map_smul, smul_eq_mul]
  simp

theorem pluck_zero (z x) (h : weight m z = 0) : pluck m z x = 0 :=
  Complex.ext (by rw [pluck_re, h, zero_mul]; rfl) (by rw [pluck_im, h, zero_mul]; rfl)

theorem pluck_cont (x) : Continuous (fun z => pluck m z x) := by
  have c (y) : Continuous (fun z => weight m z * Keys.readout (keyAt m z) y) :=
    (weight_cont m).mul ((Keys.smooth.continuous.comp (keyAt_cont m)).clm_apply continuous_const)
  have e := funext (fun z => Complex.re_add_im (pluck m z x))
  rw [← e]
  simp only [pluck_re, pluck_im]
  exact (Complex.continuous_ofReal.comp (c _)).add
    ((Complex.continuous_ofReal.comp (c _)).mul continuous_const)

def slot (x : ZC) : ℝ →ᵇ ℂ where
  toFun z := pluck m z x
  continuous_toFun := pluck_cont m x
  map_bounded' := by
    obtain ⟨_, _, hc, h⟩ := weight_compact m
    have g : HasCompactSupport (fun z => pluck m z x) :=
      .of_support_subset_isCompact hc (fun z hz => h z fun e => hz (pluck_zero m z x e))
    exact Metric.isBounded_range_iff.mp (g.isCompact_range (pluck_cont m x)).isBounded

def stringMap : ZC →ₗ[ℂ] Fiber m where
  toFun x := ⟨slot m x, fun z h => pluck_zero m z x h⟩
  map_add' x y := Subtype.ext (BoundedContinuousFunction.ext fun z => map_add (pluck m z) x y)
  map_smul' c x := Subtype.ext (BoundedContinuousFunction.ext fun z => map_smul (pluck m z) c x)

theorem string_dense : DenseRange (stringMap m) := by
  refine Metric.denseRange_iff.mpr fun g ε he => ?_
  obtain ⟨K, hK, cK, h⟩ := weight_compact m
  let := isCompact_iff_compactSpace.mp cK
  have a (L : ℂ →L[ℝ] ℝ) :=
    Keys.approx_factor (X := K) _ ((keyAt_cont m).comp continuous_subtype_val)
      (fun x y e => Subtype.ext (keyAt_inj m (hK x.2) (hK y.2) e))
      ((L.continuous.comp g.val.continuous).comp continuous_subtype_val)
      ((weight_cont m).comp continuous_subtype_val) (fun _ => weight_nonneg m _)
      (fun z hz => (congrArg L (g.property z hz)).trans (map_zero _))
      (half_pos (half_pos he))
  obtain ⟨u, hu⟩ := a Complex.reCLM
  obtain ⟨v, hv⟩ := a Complex.imCLM
  refine ⟨zView.join (u, v), ?_⟩
  rw [dist_comm, Subtype.dist_eq]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos he).le).mpr fun z => ?_)
    (half_lt_self he)
  change dist (pluck m z _) _ ≤ _
  by_cases hz : weight m z = 0
  · rw [pluck_zero _ _ _ hz, g.property z hz, dist_self]
    exact (half_pos he).le
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, pluck_re, pluck_im, View.rp_join, View.ip_join]
  exact (add_le_add (hu ⟨z, h z hz⟩).le (hv ⟨z, h z hz⟩).le).trans_eq (add_halves _)

/-! ## Effective projection -/

def amp (j : ℕ) := gain m.lam ^ (N F + j)

theorem amp_ne (j) : amp m j ≠ 0 := pow_ne_zero _ (gain_ne m.right)

theorem amp_diff : amp m 2 - amp m 1 = -m.lam * amp m 2 := by
  have e : amp m 2 * (1 + m.lam) = amp m 1 := by
    unfold amp
    rw [show N F + 2 = N F + 1 + 1 from rfl, pow_succ, mul_assoc, gain,
      inv_mul_cancel₀ (plus_lam_ne m.right), mul_one]
  rw [← e]
  ring

/-- Change of tilt amplitude for opposite side.
(Explicit noncomputable to avoid compiling the map.) -/
noncomputable def mirror : (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ where
  toFun x := (x.1, -m.lam * x.1 - x.2)
  map_add' x y := Prod.ext rfl (by dsimp; ring)
  map_smul' r x := Prod.ext rfl (by dsimp; ring)

def turn := if m.i then mirror m else LinearMap.id

theorem turn_twice (x) : turn m (turn m x) = x := by
  unfold turn
  split
  · exact Prod.ext rfl (sub_sub_cancel ..)
  · rfl

/-- Smoothing layers amplify by `amp`; tilt is exchanged if
necessary, and key amplitudes play through the frozen profile. -/
def route : m.Map :=
  ((turn m).prodMap (stringMap m)).comp ((amp m 2) • LinearMap.id)

abbrev proj := m.proj (route m)

theorem route_apply (z) :
    route m z = (turn m (amp m 2 • z.1), stringMap m (amp m 2 • z.2)) := rfl

theorem proj_page (z) :
    (proj m z).1 = if m.i then z.2.2 else z.2.1 := by
  unfold proj ChannelMode.proj
  split <;> rfl

theorem proj_route (z) : (proj m z).2 = route m z.1 := rfl

theorem dense : DenseRange (proj m) := by
  have h : DenseRange (id : F.Leaf → F.Leaf) := Function.surjective_id.denseRange
  have g : DenseRange (id : ℂ × ℂ → ℂ × ℂ) := Function.surjective_id.denseRange
  refine Dense.mono ?_ (h.prodMap (g.prodMap (string_dense m)))
  rintro _ ⟨⟨v, p, k⟩, rfl⟩
  refine ⟨(((amp m 2)⁻¹ • turn m p, (amp m 2)⁻¹ • k), (v, v)), Prod.ext ?_ ?_⟩
  · rw [proj_page]
    exact ite_self _
  · rw [proj_route, route_apply, smul_inv_smul₀ (amp_ne m _), smul_inv_smul₀ (amp_ne m _),
      turn_twice]
    rfl

/-! ## Exact echo identities -/

def unturn : (ℂ × ℂ) →L[ℝ] ℝ × ℝ :=
  (View.scalar.prod View.scalar).rp.comp
    ((LinearMap.toContinuousLinearMap ((amp m 2)⁻¹ • turn m)).restrictScalars ℝ)

open ContinuousLinearMap in
/-- From effective inputs, also recover the raw scalar and bulk readings. -/
def pickup : m.Eff →L[ℝ] Pad × F.Sheet :=
  ((0 : m.Eff →L[ℝ] ℝ).prod
    (((unturn m).comp (fst ℝ _ _)).comp (snd ℝ _ _))).prod (F.page.rp.comp (fst ℝ _ _))

/-- Slot evaluation (z in frozen, not normalized units). -/
def sound (z : ℝ) : m.Eff →ₗ[ℝ] ℝ where
  toFun e := m.shore.o * (e.2.2.val z).re
  map_add' a b := by rw [← mul_add]; rfl
  map_smul' d a := by
    change m.shore.o * (d • (a.2.2.val z)).re = d * _
    simp [Complex.real_smul, mul_left_comm]

def blank : Pad × F.Sheet := ((m.a, 0, 0), F.arc m.i m.a)

structure Echo (x : F.Path) (s : ℝ) (e : m.Eff) : Prop where
  sight : (pad x s, F.bulk m.i x s) = blank m + pickup m e
  tone : ∀ t, keyed F.toRun m.i (state x s) t =
    ground F.toRun m.i m.a t + sound m (scale m * t) e
  w : w 2 x s = e.2.1.1.re
  p : (beat x s).p m.i = m.shore.r.P 0 + e.2.1.2.re

theorem pickup_proj (z) :
    pickup m (proj m z) = ((0, z.1.1.1.re, z.1.1.2.re),
      F.page.rp (proj m z).1) := by
  have h : (amp m 2)⁻¹ • turn m (proj m z).2.1 = z.1.1 := by
    rw [proj_route, route_apply, turn_twice, inv_smul_smul₀ (amp_ne m 2)]
  exact Prod.ext (Prod.ext rfl (congrArg (View.scalar.prod View.scalar).rp h)) rfl

theorem key_proj (z) (t : ℝ) :
    keyed F.toRun m.i (m.a, zView.rp (amp m 2 • z.1.2)) t =
      ground F.toRun m.i m.a t + sound m (scale m * t) (proj m z) := by
  rw [keyed, mul_add, mul_one, weight_ground]
  congr 1
  change _ = m.shore.o * ((proj m z).2.2.val _).re
  rw [proj_route, route_apply]
  change _ = m.shore.o * (pluck m _ _).re
  rw [pluck_re, keyAt, mul_div_cancel_left₀ _ (scale_pos m).ne', mul_assoc]

/-- The raw trial for exact computations (scale folded into z). -/
def ride (cut : ℝ) (z : F.Z) : F.Path :=
  fun t => F.base.point m.a + F.oscRead (osc m.lam (max t cut) • z)

section
variable {cut s : ℝ} (hs : cut ≤ s)
include hs

private theorem layer_mode {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] (L : X →L[ℝ] E)
    (a : X) {x : F.Path} {f : F.Path → ℝ → E}
    (hf : ∀ t, f x t = L (osc m.lam (max t cut) • a)) (j : ℕ) :
    layer j f x s = L (amp m j • osc m.lam s • a) := by
  let G := L.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight a).restrictScalars ℝ)
  have e (t) : f x t = G (osc m.lam (max t cut)) := hf t
  have h : Signal (f x) := by
    rw [funext e]
    have c : Continuous (osc m.lam) :=
      continuous_iff_continuousAt.mpr fun _ => (osc_deriv ..).continuousAt
    exact ⟨G.continuous.comp (c.comp (continuous_id.max continuous_const)),
      ‖G‖ * ‖osc m.lam cut‖, fun _ => (G.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (osc_le m.right (le_max_right ..)) (norm_nonneg _))⟩
  have g := smooth_mode m.right h (d := 1) (z := 1) (L := G)
    (s := cut) (fun t ht => by rw [e, max_eq_left ht, one_mul, one_smul]) (N F + j) s hs
  rw [one_mul, one_smul] at g
  rw [smul_smul]
  exact g

private theorem bulk_ride (z : F.Z) : F.bulk m.i (ride m cut z) s =
    F.arc m.i m.a + F.page.rp (proj m (osc m.lam s • z)).1 := by
  rw [proj_page]
  unfold Frame.bulk ride
  rw [max_eq_left hs]
  cases m.i <;> rfl

theorem ride_echo (z : F.Z) : Echo m (ride m cut z) s (proj m (osc m.lam s • z)) := by
  let x := ride m cut z
  let y := osc m.lam s • z
  have a : sel x = fun _ => m.a := funext fun _ => add_zero _
  have a' : st x = fun _ => (F.shore false m.a).r.P 0 := by unfold st; rw [a]
  have b (j) : w j x s = (amp m j * y.1.1.1).re :=
    layer_mode (f := stretch) (x := x) m hs Complex.reCLM z.1.1.1 (fun _ => zero_add _) j
  have b' : dw 1 x s = (-m.lam * (amp m 2 * y.1.1.1)).re := by
    rw [dw, b, b, ← Complex.sub_re, ← sub_mul, amp_diff, mul_assoc]
  have p : layer 2 tilt x s = (amp m 2 * y.1.1.2).re :=
    layer_mode m hs Complex.reCLM z.1.1.2 (fun _ => zero_add _) 2
  have k : layer 2 keys x s = zView.rp (amp m 2 • y.1.2) :=
    layer_mode m hs zView.rp z.1.2 (fun _ => zero_add _) 2
  show Echo m x s (proj m y)
  constructor
  · rw [pickup_proj]
    refine Prod.ext ?_ (bulk_ride m hs z)
    unfold pad x ride
    rw [max_eq_left hs]
    rfl
  · intro t
    rw [state, k, layer, a, smooth_const]
    exact key_proj m y t
  · rw [proj_route, route_apply, b, turn]
    split <;> rfl
  · have p' : leadP 2 x s = (F.shore false m.a).r.P 0 + (amp m 2 * y.1.1.2).re := by
      rw [leadP, p, layer, a', smooth_const]
    rw [proj_route, route_apply, turn]
    change _ = (F.shore m.i m.a).r.P 0 + _
    dsimp only
    cases m.i
    · exact p'
    · let P := (F.shore false m.a).r.P 0
      have g : (F.shore true m.a).r.P 0 = 1 - P := (F.shore false m.a).other_P
      rw [g]
      change 1 + dw 1 x s - leadP 2 x s = _ + (-m.lam * (amp m 2 * y.1.1.1) -
        amp m 2 * y.1.1.2).re
      rw [b', p', Complex.sub_re]
      unfold P
      abel

end

theorem still_echo (s : ℝ) : Echo m (F.base.still m.a) s 0 := by
  have e : ride m s 0 = F.base.still m.a := by ext t : 1; simp [ride, Base.still]
  simpa only [e, smul_zero, map_zero] using ride_echo m (le_refl s) 0

theorem probe_echo [UIdx] (z : F.Z) {s : ℝ} (hs : m.bench.cut ≤ s) :
    Echo m (m.bench.probe z) s (m.bench.d z • osc m.lam s • proj m z) := by
  have e : m.bench.probe z = ride m m.bench.cut (m.bench.d z • z) := by
    ext t : 1
    rw [Bench.probe, ride, smul_comm _ (m.bench.d z), ← map_smul]
    rfl
  rw [e, smul_comm, ← LinearMap.map_smul_of_tower, ← map_smul]
  exact ride_echo m hs _

theorem sound_near {z : Hy ℝ} {v : ℝ} (hz : z ⇢ v)
    {d : Hy m.Eff} {e : m.Eff} (hd : d ⇢ e) : sound m z d ⇢ sound m v e := by
  have a := hd.snd.snd.map_nhds continuous_subtype_val.continuousAt
  have b := (a.prodMk hz).map_nhds continuous_eval.continuousAt
  exact (Near.const _).mul (b.map_nhds Complex.continuous_re.continuousAt)

theorem sec_exact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ}
    (hd : d ≠ 0) {x y z : E} (h : x = y + d • z) : sec d x y = z := by
  rw [sec, h, add_sub_cancel_left, inv_smul_smul₀ hd]

theorem echo_feed {x : F.Path} {d : ℝ} {e : m.Eff} (h : Echo m x 0 (d • e))
    (hq : 0 < (knot x 0).q) (v : ℝ) :
    let g := (make F).port m.i x
    g.feed (0, v * (speed (g.q 0) / scale m)) = m.shore.r.f 0 v + d • sound m v e := by
  change keyed F.toRun m.i (state x 0)
    (v * (speed (knot x 0).q / scale m) / speed (knot x 0).q) = _
  rw [h.tone, ← mul_div_assoc, mul_div_right_comm, mul_div_cancel_right₀ _ (speed_pos hq).ne']
  rw [mul_div_cancel₀ _ (scale_pos m).ne', map_smul, ground, ← scale,
    mul_div_cancel₀ _ (scale_pos m).ne']
  rfl

theorem response : (make F).Response m (route m) := by
  intro z e h
  have hd : Ev (m.bench.d z ≠ 0) := (m.bench.pos z).mono fun g => g.ne'
  have g : Ev (Echo m (m.bench.probe z) 0 (m.bench.d z • proj m z)) :=
    filter_all _ => by
      have p := probe_echo m z ¡(m.bench.far.ev (eventually_le_atBot 0))
      rwa [osc_zero, one_smul] at p
  have mark := m.bench.mark z 0
  have wsec : sec (m.bench.d z) (w 2 (m.bench.probe z) 0) 0 ⇢ e.2.1.1.re :=
    (h.snd.fst.fst.map_nhds Complex.continuous_re.continuousAt).congr
      (filter_all _ => by
        symm
        apply sec_exact ¡hd
        rw [(¡g).w, zero_add]
        exact map_smul Complex.reCLM _ (proj m z).2.1.1)
  refine ⟨?_, ?_, fun v _ => ?_⟩
  · have n := limit_sec hd ((safe_w F m.i 2).glow.plays.lim mark)
        (.const _) wsec (Real.hasStrictDerivAt_exp 0)
    simpa using! n
  · refine (h.snd.fst.snd.map_nhds Complex.continuous_re.continuousAt).congr ?_
    exact filter_all _ => (sec_exact ¡hd ((¡g).p.trans (congrArg (m.shore.r.P 0 + ·)
      (map_smul Complex.reCLM _ (proj m z).2.1.2)))).symm
  · have q := knot_good mark.good 0
    exact (sound_near m (.const v) h).congr
      (filter_all _ => (sec_exact ¡hd (echo_feed m ¡g (¡q).q_pos v)).symm)

/-! ## Echo fans -/

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : Fan}

private theorem mix_zero {l : Tri → X} (e : p.mix l = 0) (T : X →ₗ[ℝ] Y) :
    p.mix (fun i => T (l i)) = 0 := by
  simpa only [Fan.mix, map_add, map_smul, map_zero] using congrArg T e

private theorem mix_smul {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {l : Tri → W} (e : p.mix l = 0) (r : ℂ) : p.mix (fun i => r • l i) = 0 := by
  unfold Fan.mix at *
  rw [smul_comm _ r, smul_comm (p.w 1) r, smul_comm (p.w 2) r,
      ← smul_add, ← smul_add, e, smul_zero]

private theorem lit_correct {a : Y} {x y : Hy (Tri → Bool → Y)} {b : Hy (Tri → Y)}
    (h : p.Lit a x) (g : p.Beam b)
    (plus : ∀ i : Tri, Ev (y i true = x i true + p.d i • b i))
    (minus : ∀ i : Tri, Ev (y i false = x i false)) :
    p.Lit a y := by
  apply Fan.Lit.mk' (fun i => (h.lim i false).congr ((minus i).mono Eq.symm))
  refine (h.beam.add g).congr (fun i => ?_)
  exact filter_all _ => by rw [¡(plus i), ¡(minus i), sec, sec, add_sub_right_comm, smul_add,
    inv_smul_smul₀ ¡(p.nz i)]

end

/-- Effective amplitudes c at the window origins of an echo fan.
They must have shadows (we use slot point evaluations at varying arguments).
The Echo identities are exact, including at offsets, with minus input
carrying zero amplitude and plus carrying `d • c` modulated. -/
structure Choir (P : Panel F.scene) (c : Hy (Tri → m.Eff)) (l : Tri → m.Eff) : Prop where
  center : P.a = m.a
  limit : ∀ i : Tri, c i ⇢ l i
  cancel : P.mix l = 0
  plus : ∀ (i : Tri) (t : Hy ℝ), t ≲ 1 →
    Ev (Echo m (P.u i true) (P.s i + t) (P.d i • osc m.lam t • c i))
  minus : ∀ (i : Tri) (t : Hy ℝ), t ≲ 1 →
    Ev (Echo m (P.u i false) (P.s i + t) 0)

namespace Choir
variable {m} {P : Panel F.scene} {c : Hy (Tri → m.Eff)} {l : Tri → m.Eff}
  (h : Choir m P c l)
include h

theorem osc_limit {t : Hy ℝ} {u} (ht : t ⇢ u) (i : Tri) :
    osc m.lam t • c i ⇢ osc m.lam u • l i :=
  (ht.map_nhds (osc_deriv ..).continuousAt).smul (h.limit i)

theorem osc_cancel (u : ℝ) : P.mix (fun i => osc m.lam u • l i) = 0 :=
  mix_smul h.cancel _

theorem test : (lens F m.i).test P := by
  change Seeing m.i P
  constructor
  · intro t ht
    obtain ⟨u, hu⟩ := ht.nearS
    have b := Fan.Beam.of_lim (p := P.toFan) (x := fun i => osc m.lam t • c i)
      (h.osc_limit hu) (h.osc_cancel u)
    rw [h.center]
    refine lit_correct (Fan.Lit.const (blank m)) (b.map (pickup m)) ?_ ?_
    · exact fun i => filter_all _ => by rw [(¡(h.plus i t ht)).sight, map_smul]
    · exact fun i => filter_all _ => by rw [(¡(h.minus i t ht)).sight, map_zero, add_zero]
  · intro u t ht v z hz
    have f : ContDiff ℝ ∞ (ground F.toRun m.i m.a) :=
      (ground_smooth F.toRun m.i).fun_comp (contDiff_const.prodMk contDiff_id)
    have b : P.Beam (fun i => sound m (scale m * z i true) (osc m.lam (t i) • c i)) :=
      .of_lim
        (fun i => sound_near m ((Near.const _).mul (hz.lim i true)) (h.osc_limit (ht i) i))
        (mix_zero (h.osc_cancel u) (sound m (scale m * v)))
    rw [h.center]
    refine lit_correct (hz.map ((f.of_le (by simp)).contDiffAt)) b ?_ ?_
    · exact fun i => filter_all _ => by rw [(¡(h.plus i _ (ht i).bS)).tone, map_smul]
    · exact fun i => filter_all _ => by rw [(¡(h.minus i _ (ht i).bS)).tone, map_zero, add_zero]

end Choir

theorem echo_after (z : Hy F.Z) {r : Hy ℝ} (hr : After 0 r) {t : Hy ℝ} (ht : t ≲ 1) :
    Ev (Echo m (m.bench.probe z) (r+t)
      (m.bench.d z • osc m.lam t • osc m.lam r • proj m z)) := by
  filter_upwards [m.bench.not_cut (hr.trans (.add ht))] with _ h
  rw [smul_smul (osc ..), mul_comm, ← osc_add]
  exact probe_echo m z h

theorem shift_limit {z : Hy F.Z} {s r : Hy ℝ} {l : m.Eff}
    (hr : After s r) (h : osc m.lam s • proj m z ⇢ l) :
    ∃ l', (Real.exp (F.scene.c * (r-s)))⁻¹ • osc m.lam r • proj m z ⇢ l' := by
  obtain ⟨v, hv⟩ := hr
  have a : After 0 (r-s) := ⟨v, filter_all _ => by
    rw [zero_add]; exact le_sub_iff_add_le'.mpr ¡hv⟩
  have b : (Real.exp (F.scene.c * (r-s)))⁻¹ ≲ 1 := by
    refine bound_one_iff.mpr ⟨(Real.exp (F.scene.c * v))⁻¹, ?_⟩
    exact filter_all _ => by
      rw [abs_of_pos (by positivity)]
      exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr ¡hv) F.c_pos.le))
  obtain ⟨_, p⟩ := b.nearS
  obtain ⟨_, e⟩ := (Bench.osc_bound m.right a).nearV
  exact ⟨_, (p.smul (e.smul h)).congr
    (filter_all _ => by rw [smul_smul (osc ..), ← osc_add, sub_add_cancel])⟩

theorem display : Display m.bench (lens F m.i) (proj m) where
  dense := dense m
  panels w z s hs l h he := by
    have a (i : Tri) : After 0 (s i) := .of_sub (by simpa only [sub_zero] using hs i)
    constructor
    · exact Choir.test (c := fun i => osc m.lam (s i) • proj m (z i))
        ⟨rfl, h, he, fun i _ ht => echo_after m (z i) (a i) ht,
          fun _ _ _ => filter_all _ => still_echo m _⟩
    · intro i r hr e
      change After (s i) r at hr
      refine ⟨m.a, (m.bench.sample (z i) r).mark, ?_⟩
      obtain ⟨l', hh⟩ := shift_limit m hr (h i)
      refine Choir.test (c := fun _ => (Real.exp (F.scene.c * (r-s i)))⁻¹ •
        osc m.lam r • proj m (z i)) (l := fun _ => l')
        ⟨rfl, fun _ => hh, ?_, ?_, fun _ _ _ => filter_all _ => still_echo m _⟩
      · simp [Fan.mix, Panel.one]
      · intro j t ht
        filter_upwards [echo_after m (z i) ((a i).trans hr) ht] with _ g
        change Echo m (m.bench.probe (z i)) (r+t)
          (cost F.scene.c (s i) (m.bench.d (z i)) r • osc m.lam t •
            (Real.exp (F.scene.c * (r-s i)))⁻¹ • osc m.lam r • proj m (z i))
        rw [cost, mul_smul, smul_comm (osc ..) (_⁻¹),
          smul_inv_smul₀ (Real.exp_pos _).ne']
        exact g

theorem provider : API where
  make F := ⟨make F, of_display fun m => ⟨route m, display m, response m⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Seam.Harness.provider

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Seam.Harness
