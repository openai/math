module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactShapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.Coast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaPhysical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeRegularity
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Shape rules

Pullback of the ordinary spacetime torus Sobolev gauge by time
scaling and winding. We check the rules stated in `ShapeAPI` together
for real periodic and complex twisted fields, via `RCLike`.

In addition to the chain rules we use a direct L² comparison of the
jet norms (Jacobian a harmless scalar). The losses due to period, twist,
order (etc.) are handled by the budgets. For density with spatial
support, we use the core's smoothing operator with an appropriate
stencil at the rim; we don't need density in a weaker support convention
or estimates for squeezed cutoffs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact

set_option autoImplicit false

noncomputable section

namespace ShapeProof

open Micro Storm Ultra Ground Set MeasureTheory Filter
open scoped ContDiff FastInstances

variable {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Time scaling -/

variable {p : ℝ}

def d (p : ℝ) (i : Fin 4) : ℝ := if i = 0 then p else 1

def D (p : ℝ) : V 4 →L[ℝ] V 4 :=
  (Matrix.toLin' (Matrix.diagonal (d p))).toContinuousLinearMap

theorem D_apply (p : ℝ) (x : V 4) (i) : D p x i = d p i * x i := by
  simp [D, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem D_time (p : ℝ) (x : V 4) : D p x 0 = p * x 0 := by simp [D_apply, d]

theorem D_sp (p : ℝ) (x : V 4) : sp (D p x) = sp x := by
  funext i
  simp [sp, D_apply, d]

theorem D_tx (p : ℝ) (t : ℝ) (x : V 3) : D p (tx t x) = tx (p * t) x := by
  simpa only [D_time, D_sp, sp_tx, tx_zero] using (tx_sp (D p (tx t x))).symm

theorem D_inv (hp : 0 < p) (x : V 4) : D p (D p⁻¹ x) = x := by
  rw [← tx_sp x, D_tx, D_tx, mul_inv_cancel_left₀ hp.ne']

theorem D_inv' (hp : 0 < p) (x : V 4) : D p⁻¹ (D p x) = x := by
  simpa using D_inv (inv_pos.mpr hp) x

theorem D_det (p : ℝ) : (D p).det = p := by
  change LinearMap.det (Matrix.toLin' (Matrix.diagonal (d p))) = _
  simp [LinearMap.det_toLin', Matrix.det_diagonal, d]

theorem norm_D (hp : 0 < p) : ‖D p‖ ≤ max 1 p := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [D_apply, norm_mul]
  refine mul_le_mul ?_ (norm_le_pi_norm ..) (norm_nonneg _) (by positivity)
  unfold d
  split <;> simp [Real.norm_of_nonneg hp.le]

theorem D_window (hp : 0 < p) (x : V 4) : D p x 0 ∈ Icc 0 p ↔ x 0 ∈ Icc 0 1 := by
  simp only [mem_Icc, D_time, mul_nonneg_iff_of_pos_left hp]
  rw [← mul_le_mul_iff_right₀ hp (b := x 0) (c := 1), mul_one]

theorem D_integral (hp : 0 < p) (f : V 4 → ℝ) :
    ∫ x in cell p, f x = p * ∫ x in cell 1, f (D p x) := by
  have hx x : D p x ∈ cell p ↔ x ∈ cell 1 := by
    simp only [cell, strip, mem_ofPred, D_window hp, D_sp]
  have he : D p '' cell 1 = cell p :=
    Subset.antisymm (image_subset_iff.mpr fun x h => (hx x).mpr h)
      fun x h => ⟨D p⁻¹ x, (hx _).mp (by rwa [D_inv hp]), D_inv hp x⟩
  rw [← he, integral_image_eq_integral_abs_det_fderiv_smul _
    (compact_cell 1).measurableSet (fun _ _ => (D p).hasFDerivAt.hasFDerivWithinAt)
    (Function.LeftInverse.injective (D_inv' hp)).injOn]
  simp_rw [D_det, abs_of_pos hp, smul_eq_mul, integral_const_mul]

theorem cell_integral {f : V 4 → ℝ} (hf : TPer f) :
    ∫ x in cell 1, f x = ∫ x, f x ∂tvol := by
  have e : cell 1 = Metric.closedBall (tx (1 / 2) 0) (1 / 2) := by
    ext x
    rw [Metric.mem_closedBall, dist_eq_norm, ← tx_sp x, ← tx_sub, norm_tx, max_le_iff]
    simp only [cell, strip, mem_ofPred, sp_tx, tx_zero, Ha.mem_cube, sub_zero]
    apply and_congr_left'
    rw [Real.norm_eq_abs, abs_sub_le_iff, mem_Icc]
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith only [ha, hb]
  rw [e, hf.integral_closedBall]

/-! ## Winding on the unit cell -/

def slope (a : 𝕜) : V 4 →L[ℝ] 𝕜 :=
  (ContinuousLinearMap.proj (R := ℝ) 0).smulRight a

theorem slope_apply (a : 𝕜) (x : V 4) : slope a x = x 0 • a := rfl

theorem norm_slope (a : 𝕜) : ‖slope a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [slope_apply, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm ..) (norm_nonneg _)

open NormedSpace (exp exp_add exp_zero)

def wave (a : 𝕜) (x : V 4) := exp (slope a x)

theorem wave_add (a : 𝕜) (x y : V 4) : wave a (x + y) = wave a x * wave a y := by
  rw [wave, map_add, exp_add]
  rfl

theorem wave_mul (a : 𝕜) (x : V 4) : wave (-a) x * wave a x = 1 := by
  simp [wave, slope_apply, ← exp_add]

variable {a : 𝕜} {m : ℕ∞ω}

theorem cd_exp : ContDiff ℝ m (exp : 𝕜 → 𝕜) :=
  contDiff_iff_contDiffAt.mpr fun _ => (NormedSpace.exp_analytic _).contDiffAt

theorem cd_wave (a : 𝕜) : ContDiff ℝ m (wave a) :=
  cd_exp.comp (slope a).contDiff

theorem wave_bound (a : 𝕜) (s : ℕ) (x : V 4) :
    jnorm s (wave a) x ≤
      ‖wave a x‖ * (max 1 ‖a‖ ^ s * jnorm s exp (0 : 𝕜)) := by
  have h : jnorm s (wave a) 0 ≤ _ :=
    jnorm_comp_clm (slope a) cd_exp.contDiffAt
  rw [map_zero] at h
  rw [← add_zero x, ← jnorm_comp_add_left, add_zero]
  simp_rw [wave_add]
  refine (jnorm_clm_comp (ContinuousLinearMap.mul ℝ 𝕜 (wave a x))
    (cd_wave a).contDiffAt).trans ?_
  apply mul_le_mul _ (h.trans _) (jnorm_nonneg ..) (norm_nonneg _)
  · exact ContinuousLinearMap.opNorm_mul_apply_le ..
  · gcongr
    · exact jnorm_nonneg ..
    · exact norm_slope _

/-! ## Shape as torus gauge pullback -/

variable [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E]
  {u : Ground E} {f : V 4 → E}

/-- Scale and wind. -/
def reel (p : ℝ) (a : 𝕜) (u : Ground E) (x : V 4) : E :=
  wave a x • u.uncurry (D p x)

def pay (p : ℝ) (a : 𝕜) (f : V 4 → E) : Ground E :=
  curry ((fun x => wave (-a) x • f x) ∘ D p⁻¹)

section
omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem pay_eq (hp : 0 < p) (f : V 4 → E) (x) :
    (pay p a f).uncurry (D p x) = wave (-a) x • f x := by
  simp only [pay, uncurry_curry, Function.comp_apply, D_inv' hp]

theorem reel_pay (hp : 0 < p) (a : 𝕜) (f : V 4 → E) : reel p a (pay p a f) = f := by
  funext x
  rw [reel, pay_eq hp, smul_smul, mul_comm, wave_mul, one_smul]

theorem pay_reel (hp : 0 < p) (a : 𝕜) (u : Ground E) : pay p a (reel p a u) = u := by
  funext t x
  rw [pay, curry_apply, Function.comp_apply, reel, smul_smul, wave_mul,
    one_smul, D_inv hp, uncurry_tx]

theorem pay_continuous (p : ℝ) (a : 𝕜) : Continuous (pay (E := E) p a) :=
  continuous_pi fun _ => continuous_pi fun _ =>
    continuous_const.smul (continuous_apply _)

theorem reel_sub (u v : Ground E) : reel p a (u - v) = reel p a u - reel p a v :=
  funext fun _ => smul_sub ..

end

theorem cd_reel (hu : ContDiff ℝ m u.uncurry) : ContDiff ℝ m (reel p a u) :=
  (cd_wave a).smul (hu.comp (D p).contDiff)

theorem cd_pay (hf : ContDiff ℝ m f) : ContDiff ℝ m (pay p a f).uncurry := by
  rw [pay, uncurry_curry]
  exact ((cd_wave _).smul hf).comp (D _).contDiff

theorem cd_of_reel (hp : 0 < p) (h : ContDiff ℝ m (reel p a u)) :
    ContDiff ℝ m u.uncurry := by
  rw [← pay_reel hp a u]
  exact cd_pay h

def twist (p : ℝ) (a : 𝕜) (u : Ground E) : Prop :=
  ∀ t, u (t + p) = exp (-a) • u t

section
omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]

theorem per_of_reel (hp : 0 < p) (hf : TPer (reel p a u)) : u.Per univ := by
  rw [← pay_reel hp a u]
  intro t _ x k
  have e : tx 0 (grid k) = grid (Fin.cons (α := fun _ => ℤ) 0 k) := by
    funext i
    cases i using Fin.cases <;> simp [grid]
  simp only [pay, curry_apply, Function.comp_apply, D_tx, wave, slope_apply, tx_zero]
  rw [show tx (p⁻¹ * t) (x + grid k) = tx (p⁻¹ * t) x + tx 0 (grid k) by
    rw [← tx_add, add_zero], e, hf]

theorem twist_of_reel (hp : 0 < p) (hf : TPer (reel p a u)) : twist p a u := by
  rw [← pay_reel hp a u]
  intro t
  funext x
  have e : tx 1 0 = grid (Fin.cons (α := fun _ => ℤ) 1 (0 : Λ 3)) := by
    funext i
    cases i using Fin.cases <;> simp [grid]
  simp only [pay, curry_apply, Function.comp_apply, D_tx, Pi.smul_apply]
  rw [show tx (p⁻¹ * (t + p)) x = tx (p⁻¹ * t) x + tx 1 0 by
    rw [← tx_add, add_zero, mul_add, inv_mul_cancel₀ hp.ne'],
    wave_add, show wave (-a) (tx 1 0) = exp (-a) by simp [wave, slope_apply],
    e, hf, smul_smul, mul_comm]

theorem tper_reel (hw : twist p a u) (hu : u.Per univ) :
    TPer (reel p a u) := by
  have t : Function.Periodic (reel p a u) (tx 1 0) := by
    intro x
    simp only [reel, map_add, D_tx, mul_one, uncurry_apply, Pi.add_apply, tx_zero, sp_add,
      sp_tx, add_zero, wave_add]
    rw [hw, Pi.smul_apply, smul_smul, mul_assoc,
      show wave a (tx 1 0) = exp a by simp [wave, slope_apply],
      ← exp_add, add_neg_cancel, exp_zero, mul_one]
  intro x k
  have e : grid k = tx 0 (grid (fun i => k i.succ)) + k 0 • tx 1 0 := by
    funext i
    cases i using Fin.cases <;> simp [grid]
  rw [e, ← add_assoc, t.zsmul]
  simp only [reel, wave, slope_apply, map_add, D_tx, mul_zero, uncurry_apply, Pi.add_apply,
    tx_zero, zero_smul, add_zero, sp_add, sp_tx]
  rw [hu _ (mem_univ _)]

end

def drum (p : ℝ) (a : 𝕜) (s : ℕ) : Gauge (Ground E) :=
  (torGauge (sob s)).pull (reel p a)

theorem drum_valid {s} : (drum (E := E) p a s).Valid :=
  (torGauge_valid _).pull
    (fun _ _ => funext fun _ => smul_add ..) (fun _ _ => funext fun _ => smul_comm ..)

theorem class_iff {s} : Class u s univ ↔ ContDiff ℝ s u.uncurry :=
  ⟨fun h => contDiff_iff_contDiffAt.mpr fun _ => h.at (mem_univ _),
    fun h _ _ _ => h.contDiffAt⟩

theorem order {j s : ℕ} (hj : j + 3 ≤ s) : j + ((4 : ℕ) : ℝ) / 2 < s := by
  have : (j : ℝ) + 3 ≤ s := by exact_mod_cast hj
  push_cast
  linarith

/-! ## Membership, completeness, smooth approximation -/

section Rules

variable [FiniteDimensional ℝ E]

/-- Approximation in the torus Sobolev gauge by smooth fields, preserving
zeros on an inward region. Also for orders lower than the usual primary
application of `smoothPhys`, by returning to the array API. -/
private theorem tor_approx [ParaAPI] [ParaPhysAPI] {n : ℕ} {st : Stencil n}
    {O : Set (V n)} (hs : st.Inward O)
    {s : ℝ} {f : V n → E} (hf : (torGauge (sob s)).mem f) :
    ∃ g : ℕ → V n → E, (torGauge (sob s)).Tendsto g atTop f ∧
      ∀ k, TPer (g k) ∧ ContDiff ℝ ∞ (g k) ∧ (EqOn f 0 O → EqOn (g k) 0 O) := by
  obtain ⟨r, hr⟩ := hf
  change TorBall (sob s) f r at hr
  have hy (k : ℕ) : TPer (st.smoothPhys k f) ∧ ContDiff ℝ ∞ (st.smoothPhys k f) := by
    apply tor_smooth_iff.mpr
    intro t
    let u := max (max s t) (n + 2 : ℝ)
    have su : s ≤ u := (le_max_left ..).trans (le_max_left ..)
    have tu : t ≤ u := (le_max_right ..).trans (le_max_left ..)
    obtain ⟨_, _, h⟩ := ParaPhysAPI.bd_smoothPhys (E := E) st (le_max_right ..) su
    exact ⟨_, (h k hr).wmono (sob_mono tu)⟩
  refine ⟨fun k => st.smoothPhys k f, ?_, fun k => ⟨(hy k).1, (hy k).2, ?_⟩⟩
  · refine tor_tendsto_of_ray hr.per hr.continuous
      (.of_forall fun k => ⟨(hy k).1, (hy k).2.continuous⟩) ?_
    intro L
    have send (k : ℕ) : Physical.Sends (st.ssmooth k) f (st.smoothPhys k f) := by
      obtain ⟨t, ht⟩ := exists_gt (max s (n / 2 : ℝ))
      obtain ⟨_, _, h⟩ := ParaAPI.bd_ssmooth st ((le_max_left ..).trans ht.le)
      exact hr.sends_lift_sob (h k).maps (ParaAPI.flip_ssmooth st k)
        ((le_max_right ..).trans_lt ht)
    simp_rw [fun k => (send k).ray]
    exact fun _ he => ParaAPI.tendsto_ssmooth st (hr.ray L).fits he
  · intro hz
    have h := ParaPhysAPI.support_smoothPhys hs k hr.per hr.continuous hz
    exact fun x hx => of_not_not fun ne => h (subset_tsupport _ ne) (subset_closure hx)

omit [IsScalarTower ℝ 𝕜 E] in
theorem drum_compact (hp : 0 < p) {s : ℕ} (hs : 3 ≤ s) (r : ℝ) :
    IsCompact {u : Ground E | drum p a s u r} := by
  have e : {u : Ground E | drum p a s u r} = pay p a '' {f | TorBall (sob s) f r} := by
    ext u
    refine ⟨fun h => ⟨reel p a u, h, pay_reel hp _ _⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩
    change TorBall _ (reel p a _) _
    rw [reel_pay hp]
    exact hf
  rw [e]
  exact (isCompact_torBall_sob (by simpa using order (j := 0) hs) r).image (pay_continuous ..)

variable [ParaAPI] [ParaPhysAPI] [GeometryAPI]

theorem drum_approx (hp : 0 < p) {r : ℝ} (hr : r ∈ Icc 0.11 0.14) {s : ℕ}
    (hu : (drum p a s).mem u) :
    ∃ v : ℕ → Ground E, (drum p a s).Tendsto v atTop u ∧
      ∀ n, (drum p a s).mem (v n) ∧ (InBall r u → InBall r (v n)) ∧
        ContDiff ℝ ∞ (v n).uncurry := by
  obtain ⟨st, hs⟩ := GeometryAPI.rim hr
  obtain ⟨f, hf, h⟩ := tor_approx hs (s := s) (f := reel p a u) hu
  refine ⟨fun n => pay p a (f n), fun ε he => (hf ε he).mono fun n hn => ?_, fun n =>
    ⟨?_, fun hz => ?_, cd_pay (h n).2.1⟩⟩
  · change TorBall _ (reel p a _) _
    rwa [reel_sub, reel_pay hp]
  · change (torGauge (sob s)).mem (reel p a _)
    rw [reel_pay hp]
    exact tor_mem_sob (h n).1 ((h n).2.1.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl
  · intro t x hx
    have e : EqOn (reel p a u) 0 {q | sp q ∈ Ha.outer r} := by
      intro q hq
      rw [reel, uncurry_apply, hz _ _ (by rwa [D_sp]), smul_zero]
      rfl
    change pay p a (f n) t x = 0
    rw [pay, curry_apply, Function.comp_apply, (h n).2.2 e (by simpa [D_sp] using hx),
      Pi.zero_apply, smul_zero]

theorem rules (hp : 0 < p) : ShapeRules (E := E) (twist p a) (drum p a) where
  separated {s} u hu := by
    have e : reel p a u = 0 := torGauge_separated (sob s) hu
    rw [← pay_reel hp a u, e]
    funext t x
    exact smul_zero _
  per := by rintro s u ⟨_, h⟩; exact per_of_reel hp (TorBall.per h)
  turn := by rintro s u ⟨_, h⟩; exact twist_of_reel hp (TorBall.per h)
  mem hw hu hc := tor_mem_sob (tper_reel hw hu) (cd_reel (class_iff.mp hc)) le_rfl
  cd := by
    rintro s u ⟨r, h⟩
    change TorBall (sob s) (reel p a u) r at h
    apply class_iff.mpr
    apply cd_of_reel hp (a := a)
    by_cases hs : 3 ≤ s
    · exact h.contDiff (order (by omega))
    · simpa [show s - 3 = 0 by omega] using h.continuous
  compact hs := drum_compact hp hs _
  complete hs := drum_valid.complete_of_compact (drum_compact hp hs)
  approx _ hu := by
    obtain ⟨v, hv, h⟩ := drum_approx hp (r := 0.12) (by constructor <;> norm_num) hu
    exact ⟨v, hv, fun n => ⟨(h n).1, (h n).2.2⟩⟩
  approx_ball hr _ hu hz := by
    obtain ⟨v, hv, h⟩ := drum_approx hp hr hu
    exact ⟨v, hv, fun n => ⟨(h n).1, (h n).2.1 hz, (h n).2.2⟩⟩

end Rules

/-! ## Cell integrals and sup test -/

theorem iso_iff {T : Set ℝ} (hT : Span T) {s : ℕ} (hu : ContDiff ℝ s u.uncurry)
    {r : ℝ} :
    Iso s T u r ↔ 0 ≤ r ∧ ∀ x : V 4, x 0 ∈ T → jnorm s u.uncurry x ≤ r := by
  have hc := convex_slab hT.convex
  refine Gauge.cube_ofNorm_iff.trans (and_congr_right' ?_)
  rw [axBound_iff_of_contDiffOn one_pos one_pos hc
    (.inr ⟨hc, hT.interior_slab_nonempty⟩) hu.contDiffOn]
  have e {k} (hk : k ≤ s) {x : V 4} (hx : x 0 ∈ T) :=
    iteratedFDerivWithin_eq_iteratedFDeriv (f := u.uncurry) hT.uniqueDiffOn_slab
      ((hu.of_le (Nat.cast_le.mpr hk)).contDiffAt) hx
  simp only [one_pow, div_one, jnorm_le_iff]
  refine ⟨fun h x hx k hk => ?_, fun h k hk x hx => ?_⟩
  · rw [← e hk hx]; exact h k hk x hx
  · rw [e hk hx]; exact h x hx k hk

/-- L² size on the time-normalized cell. -/
def size (f : V 4 → ℝ) := √(∫ x in cell 1, f x ^ 2)

theorem size_nonneg (g) : 0 ≤ size g := Real.sqrt_nonneg _

theorem shapeL2_eq (hp : 0 < p) (s) (u : Ground E) :
    shapeL2 p s u = √p * size (jnorm s u.uncurry ∘ D p) := by
  rw [shapeL2, D_integral hp, Real.sqrt_mul hp.le]
  rfl

theorem size_dn (g) : size g = dn (cell 1) 1 g := by
  simp [size, dn]

theorem tvol_jet {s} (hf : TPer f) :
    ∫ x, jnorm s f x ^ 2 ∂tvol = (size (jnorm s f)) ^ 2 := by
  rw [size, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _), cell_integral]
  intro x k
  dsimp only
  rw [tper_jnorm hf s x k]

variable {B : Budget}

theorem size_compare {F G : Hy (V 4 → ℝ)}
    (hf : Ev (Continuous F)) (hg : Ev (Continuous G))
    (h : ∀ x : Hy (V 4), Ev (x ∈ cell 1) → F x ≲[B] G x) :
    size F ≲[B] size G := by
  obtain ⟨C, hC, hp, he⟩ := B.uniform (· ∈ cell 1) F G h
  refine .trans (.of_le (.of_forall (size_nonneg _)) ?_)
    (.mul_left (B.bound_one.mpr hC) .rfl)
  filter_upwards [hf, hg, hp, he] with i hf hg hp he
  rw [size_dn, size_dn]
  refine dn_le_mul (compact_cell _) continuousOn_const continuousOn_const
    hf.continuousOn hg.continuousOn hp.le fun x hx => ?_
  rw [Pi.one_apply, one_mul, one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he x hx) _

variable {R : Hy ℝ → Hy ℝ → Prop} {A : Hy ℝ} {s : ℕ}

theorem size_of_tor [GRel R B] [FiniteDimensional ℝ E] {F : Hy (V 4 → E)}
    (h : GBound R (torGauge (sob s)) F A) (hf : Ev (ContDiff ℝ s F)) :
    R (size (jnorm s F)) A := by
  obtain ⟨C, hC, hC'⟩ := torBall_jnorm_l2 4 s E
  obtain ⟨_, h, h'⟩ := h
  refine GRel.pre (.trans (.of_le (.of_forall (size_nonneg _)) ?_)
    (.mul_left (.const C) .rfl)) h'
  filter_upwards [hf, h] with i hf h
  have t := hC' h hf
  rw [tvol_jet (TorBall.per h)] at t
  exact le_of_sq_le_sq t (mul_nonneg hC (TorBall.nonneg h))

theorem tor_of_size [GRel R B] {F : Hy (V 4 → E)} (hp : Ev (TPer F))
    (hf : Ev (ContDiff ℝ s F)) (h : R (size (jnorm s F)) A) :
    GBound R (torGauge (sob s)) F A :=
  ⟨_, (hp.and hf).mono (fun hh =>
    torBall_of_jnorm_l2 hh.1 hh.2 (size_nonneg _) (tvol_jet hh.1).le),
    GRel.pre (.mul_left (.const _) .rfl) h⟩

/-! ## Price of winding -/

/-- The period is affordable in both directions; so are the winding
exponent and the factor itself over a period. By the jet bound on `wave`,
this also takes care of all derivatives. -/
structure Price (B : Budget) (P : Hy ℝ) (a : Hy 𝕜) : Prop extends Purse B P where
  cheap : ‖a‖ ≲[B] 1
  up (x : Hy (V 4)) : Ev (x 0 ∈ Icc 0 1) → ‖wave a x‖ ≲[B] 1
  down (x : Hy (V 4)) : Ev (x 0 ∈ Icc 0 1) → ‖wave (-a) x‖ ≲[B] 1

theorem inverse_cheap {r : Hy ℝ} (h : 1 ≲[B] r) (hr : Ev (r ≠ 0)) :
    r⁻¹ ≲[B] 1 :=
  .trans (by simpa using h.mul (Budget.Bound.rfl (x := r⁻¹)))
    (.of_ev_eq (hr.mono fun h => mul_inv_cancel₀ h))

theorem sqrt_cheap {r : Hy ℝ} (hr : Ev (0 < r)) (h : r ≲[B] 1) :
    √r ≲[B] 1 := by
  refine .trans (.of_le (.of_forall (Real.sqrt_nonneg _)) (hr.mono fun hp => ?_))
    (.add .rfl h)
  exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)

variable {P : Hy ℝ} {α : Hy 𝕜} {x : Hy (V 4)} {U : Hy (Ground E)}

theorem d_jet {F : Hy (V 4 → E)} (hp : Ev (0 < P)) (hc : P ≲[B] 1)
    (hf : JetAt B s A F (D P x)) :
    JetAt B s A (F ∘ D P) x := by
  have hd : ‖D P‖ ≲[B] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (hp.mono norm_D)) (.max .rfl hc)
  apply JetAt.of_bound (.mul_left (Budget.PowClosed.const s (.max .rfl hd)) hf.bound)
  exact hf.cd.mono fun h => ⟨h.comp _ (D _).contDiff.contDiffAt, jnorm_comp_clm _ h⟩

theorem wave_jet {F : Hy (V 4 → E)} (ha : ‖α‖ ≲[B] 1) (hw : ‖wave α x‖ ≲[B] 1)
    (hf : JetAt B s A F x) :
    JetAt B s A (fun y => wave α y • F y) x := by
  have h : JetAt B s 1 (wave α) x :=
    .of_bound (hw.mul_left ((Budget.PowClosed.const s (.max .rfl ha)).mul_left (.const _)))
      (.of_forall ⟨(cd_wave _).contDiffAt, wave_bound ..⟩)
  exact (h.bilinear (ContinuousLinearMap.lsmul ℝ 𝕜) hf (.const _)).mono (by simpa using
    (Budget.Bound.rfl (b := B) (x := A)))

namespace Price
open SmoothBranching.Extensions

variable (h : Price B P α)
include h

theorem cheap_inv : P⁻¹ ≲[B] 1 := inverse_cheap h.lower (h.pos.mono ne_of_gt)

theorem jet_iff (hx : Ev (x 0 ∈ Icc 0 1)) :
    JetAt B s A (reel P α U) x ↔ JetAt B s A U.uncurry (D P x) := by
  refine ⟨fun hf => ?_, fun hu => wave_jet h.cheap (h.up _ hx) (d_jet h.pos h.upper hu)⟩
  have hf' := wave_jet (by simpa only [norm_neg] using h.cheap) (h.down _ hx) hf
  apply (d_jet (h.pos.mono inv_pos.mpr) h.cheap_inv
    (hf'.congr_point (h.pos.mono fun hp => (D_inv' hp _).symm))).congr
  filter_upwards [h.pos] with i hp
  rw [← uncurry_curry ((fun x => _) ∘ _)]
  exact EventuallyEq.of_eq (congrArg uncurry (pay_reel hp _ _).symm)

/-- Transfer jet estimates through `reel` in L². -/
theorem on_cell (hu : Ev (ContDiff ℝ s U.uncurry)) :
    shapeL2 P s U ≲[B] size (jnorm s (reel P α U)) ∧
    size (jnorm s (reel P α U)) ≲[B] shapeL2 P s U := by
  have hf : Ev (ContDiff ℝ s (reel P α U)) := hu.mono cd_reel
  have cu : Ev (Continuous (jnorm s U.uncurry ∘ D P)) :=
    hu.mono fun hu => hu.continuous_jnorm.comp (D _).continuous
  have cf : Ev (Continuous (jnorm s (reel P α U))) := hf.mono ContDiff.continuous_jnorm
  constructor
  · refine .trans (.of_ev_eq (h.pos.mono fun hp => shapeL2_eq hp _ _))
      (.mul_left (sqrt_cheap h.pos h.upper) (size_compare cu cf fun x hx => ?_))
    exact ((h.jet_iff (hx.mono fun hx => hx.1)).mp
      ⟨hf.mono ContDiff.contDiffAt, .rfl⟩).bound
  · have e : Ev (size (jnorm s U.uncurry ∘ D P) = √(P⁻¹) * shapeL2 P s U) := by
      filter_upwards [h.pos] with i hp
      rw [shapeL2_eq hp, Real.sqrt_inv, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hp).ne']
    refine .trans (size_compare cf cu fun x hx => ?_) (.trans (.of_ev_eq e)
      (.mul_left (sqrt_cheap (h.pos.mono inv_pos.mpr) h.cheap_inv) .rfl))
    exact ((h.jet_iff (hx.mono fun hx => hx.1)).mpr
      ⟨hu.mono ContDiff.contDiffAt, .rfl⟩).bound

omit [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] in
theorem size_of_iso [GRel R B] (hu : Ev (ContDiff ℝ s U.uncurry))
    (hi : GBound R (Iso s (Icc 0 P)) U A) :
    R (shapeL2 P s U) A := by
  obtain ⟨b, hb, hA⟩ := hi
  have hs : Ev (size (fun _ => b) = b * size (fun _ => 1)) := by
    filter_upwards [hb] with i hi
    rw [size_dn, size_dn, show (fun _ : V 4 => b) = b • (fun _ => 1) from by ext; simp,
      dn_smul, abs_of_nonneg hi.1]
  refine GRel.pre (.trans (.of_ev_eq (h.pos.mono fun hp => shapeL2_eq hp _ _))
    (.mul_left (sqrt_cheap h.pos h.upper)
      (.trans (size_compare (hu.mono fun h => h.continuous_jnorm.comp (D _).continuous)
        (.of_forall continuous_const) ?_) (.trans (.of_ev_eq hs)
          (.mul_right .rfl (.const _)))))) hA
  intro x hx
  refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
  filter_upwards [h.pos, hu, hb, hx] with i hp hu hi hx
  exact ((iso_iff (.Icc hp) hu).mp hi).2 _ ((D_window hp _).mpr hx.1)

theorem iso [GRel R B] [FiniteDimensional ℝ E]
    (hf : GBound R (torGauge (sob s)) (reel P α U) A) {j : ℕ} (hj : j + 3 ≤ s) :
    GBound R (Iso j (Icc 0 P)) U A := by
  obtain ⟨r, hf, hA⟩ := hf
  change Ev (TorBall (sob s) (reel P α U) r) at hf
  have hi := order hj
  have hq (x : Hy (V 4)) : JetAt B j r (reel P α U) x :=
    .of_bound (.mul_left (.const _) .rfl)
      (hf.mono fun hf => ⟨(hf.contDiff hi).contDiffAt, hf.jnorm_le hi _⟩)
  have hjn (x : Hy (V 4)) (hx : Ev (x 0 ∈ Icc 0 P)) :
      jnorm j U.uncurry x ≲[B] r := by
    have hx' : Ev (D P⁻¹ x 0 ∈ Icc 0 1) := by
      filter_upwards [h.pos, hx] with i hp hx
      rwa [← D_window hp, D_inv hp]
    exact (((h.jet_iff hx').mp (hq _)).congr_point (h.pos.mono fun hp => D_inv hp _)).bound
  obtain ⟨C, hC, hp, hC'⟩ := B.uniform (fun x => x 0 ∈ Icc 0 P) (jnorm j U.uncurry) (fun _ => r) hjn
  refine ⟨C * |r|, ?_, GRel.pre (.mul_left (B.bound_one.mpr hC) (.abs .rfl)) hA⟩
  filter_upwards [h.pos, hf, hp, hC'] with i hP hf hp hC'
  exact (iso_iff (.Icc hP) (cd_of_reel hP (hf.contDiff hi))).mpr
    ⟨by positivity, fun x hx => (le_abs_self _).trans (hC' _ hx)⟩

end Price

/-! ## Covariance of the first-order characterization -/

def connection (a : 𝕜) (i : Fin 4) := slope a (Pi.single i 1)

theorem reel_pd (hu : ContDiff ℝ 1 u.uncurry) (i) :
    pd i (reel p a u) =
      d p i • reel p a (curry (pd i u.uncurry)) + connection a i • reel p a u := by
  have e : D p (Pi.single i 1) = d p i • (Pi.single i 1 : V 4) := by
    funext j
    simp [D_apply, Pi.single_apply]
    split <;> simp_all
  funext x
  have hd := ((hasFDerivAt_exp (𝕂 := ℝ)).comp x (slope a).hasFDerivAt).smul
    ((hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x (D p).hasFDerivAt)
  rw [pd]
  conv_lhs => rw [show reel p a u = (exp ∘ slope a) • (u.uncurry ∘ D p) from rfl, hd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, Function.comp_apply,
    Pi.add_apply, Pi.smul_apply, e, map_smul]
  rw [smul_comm _ (d p i), mul_comm, mul_smul, reel, uncurry_curry]
  rfl

variable [GRel R B]

theorem Price.g_cov (h : Price B P α) (hu : Ev (ContDiff ℝ 1 U.uncurry))
    (hf : GBound R (torGauge (sob s)) (reel P α U) A) (i) :
    GBound R (torGauge (sob s)) (pd i (reel P α U)) A ↔
    GBound R (torGauge (sob s)) (reel P α (curry (pd i U.uncurry))) A := by
  have ha : ‖connection α i‖ ≲[B] 1 := by
    simp only [connection, slope_apply, norm_smul]
    exact .mul_left (.const _) h.cheap
  have hc : GBound R (torGauge (sob s)) (connection α i • reel P α U) A := by
    have t := hf.tor_clm_mul
      (L := ContinuousLinearMap.lsmul ℝ 𝕜 (connection α i))
      (.trans (.of_le (.of_forall (norm_nonneg _))
        (.of_forall (ContinuousLinearMap.opNorm_lsmul_apply_le _))) ha)
    simp only [one_mul] at t
    exact t
  have hd : d P i ≲[B] 1 := by
    by_cases t : i = 0
    · simpa [d, t] using h.upper
    · simp only [d, ite_eq_right t]; exact .rfl
  have hd' : (d P i)⁻¹ ≲[B] 1 := by
    by_cases t : i = 0
    · simpa [d, t] using h.cheap_inv
    · simp only [d, ite_eq_right t, inv_one]; exact .rfl
  have hv : EvValid (torGauge (E := E) (n := 4) (sob s)) := torGauge_evValid _
  constructor
  · intro hpd
    have hr := hv.smul hd' (hv.sub hpd hc)
    simp only [one_mul] at hr
    apply hr.congr
    filter_upwards [h.pos, hu] with idx hp hu
    rw [reel_pd hu, add_sub_cancel_right, inv_smul_smul₀ (by unfold d; split <;> positivity)]
  · intro hpd
    have hr := hv.smul hd hpd
    simp only [one_mul] at hr
    exact (hv.add hr hc).congr (hu.mono fun hu => (reel_pd hu _).symm)

/-! ## Assemble -/

variable {χ : Hy (ℕ → Gauge (Ground E))} {wind : Hy (Ground E → Prop)}

omit [GRel R B] [IsScalarTower ℝ 𝕜 E] in
theorem reel_iff (hg : Ev (χ = drum P α)) :
    GBound R (χ s) U A ↔ GBound R (torGauge (sob s)) (reel P α U) A := by
  change _ ↔ GBound R (drum P α s) U A
  exact ⟨fun h => h.map (hg.mono fun e => by rw [e]; exact fun _ h => h),
    fun h => h.map (hg.mono fun e => by rw [e]; exact fun _ h => h)⟩

theorem Price.from_size (h : Price B P α) (hw : Ev (wind = twist P α)) (hg : Ev (χ = drum P α))
    (hi : R (shapeL2 P s U) A) (ht : Ev (wind U)) (hp : Ev (U.Per univ))
    (hu : Ev (U.Class s univ)) :
    GBound R (χ s) U A := by
  have hc := hu.mono class_iff.mp
  refine (reel_iff hg).mpr (tor_of_size ?_ (hc.mono cd_reel)
    (GRel.pre (h.on_cell hc).2 hi))
  filter_upwards [hw, ht, hp] with i hw ht hp
  exact tper_reel (hw ▸ ht) hp

theorem Price.cost [FiniteDimensional ℝ E] [TorBoxAPI] (h : Price B P α)
    (hw : Ev (wind = twist P α)) (hg : Ev (χ = drum P α)) :
    ShapeCost R P wind χ where
  jet hx hu :=
    let hc := hu.mono class_iff.mp
    GRel.pre (h.on_cell hc).1 (size_of_tor ((reel_iff hg).mp hx) (hc.mono cd_reel))
  of_jet hi := h.from_size hw hg hi
  iso hx := h.iso ((reel_iff hg).mp hx)
  of_iso hi ht hp hu := h.from_size hw hg (h.size_of_iso (hu.mono class_iff.mp) hi) ht hp hu
  deriv {s U A} hx hu i := by
    have hf := (reel_iff hg).mp hx
    have hc : Ev (ContDiff ℝ 1 U.uncurry) := by simpa using hu.mono class_iff.mp
    have hl : GBound R (torGauge (sob s)) (reel P α U) A :=
      hf.map (.of_forall fun _ hi => TorBall.wmono hi (sob_mono (by simp)))
    refine (reel_iff hg).mpr ((h.g_cov hc hl i).mp ?_)
    simpa using hf.tor_pd (hc.mono cd_reel) i
  of_deriv {s U A} hx hu hd := by
    have hf := (reel_iff hg).mp hx
    have hc : Ev (ContDiff ℝ 1 U.uncurry) := by simpa using hu.mono class_iff.mp
    refine (reel_iff hg).mpr (GBound.tor_of_pd (by simpa using hf) (hc.mono cd_reel)
      fun i => ?_)
    simpa using (h.g_cov hc hf i).mpr ((reel_iff hg).mp (hd i))

/-! ## Reduce `shapeR`, `shape` to the preceding `RCLike` setup -/

theorem price_real (h : Purse B P) : Price (𝕜 := ℝ) B P 0 where
  toPurse := h
  cheap := .const _
  up _ _ := by simp only [wave, slope_apply, smul_zero]; exact .const _
  down _ _ := by simp only [neg_zero, wave, slope_apply, smul_zero]; exact .const _

theorem periodic : (fun u : Ground E => Function.Periodic u p) = twist p (0 : ℝ) := by
  funext u
  simp only [Function.Periodic, twist, neg_zero, exp_zero, one_smul]

theorem real_drum : shapeR (E := E) p = drum p (0 : ℝ) := by
  have he : reel p (0 : ℝ) = (fun (u : Ground E) x => u (p * x 0) (sp x)) := by
    funext u x
    simp [reel, wave, slope_apply, uncurry_apply, D_time, D_sp]
  funext s
  simp only [shapeR, drum, he]

theorem wave_interval {a : ℂ} {x : V 4} (hx : x 0 ∈ Icc 0 1) :
    ‖wave a x‖ ≤ max 1 ‖Complex.exp a‖ := by
  simp only [wave, slope_apply, ← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Complex.smul_re,
    smul_eq_mul]
  rcases le_total a.re 0 with h | h
  · exact le_max_of_le_left (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos hx.1 h))
  · exact le_max_of_le_right (Real.exp_le_exp.mpr (mul_le_of_le_one_left h hx.2))

theorem log_bound {z : ℂ} (hz : z ≠ 0) :
    ‖-Complex.log z‖ ≤ max ‖z‖ ‖z‖⁻¹ + Real.pi := by
  rw [norm_neg]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_
    (by rw [Complex.log_im]; exact Complex.abs_arg_le_pi _))
  have h := norm_pos_iff.mpr hz
  rw [Complex.log_re, abs_eq_max_neg, ← Real.log_inv]
  exact max_le_max (Real.log_le_self h.le) (Real.log_le_self (inv_nonneg.mpr h.le))

theorem price_complex {z : Hy ℂ} (h : Fund B P z) : Price B P (-Complex.log z) := by
  have hinv := inverse_cheap h.zlower (h.ne.mono (fun h => norm_ne_zero_iff.mpr h))
  refine ⟨h.toPurse, .trans (.of_le (.of_forall (norm_nonneg _)) (h.ne.mono log_bound))
    ((h.zupper.max hinv).add (.const _)), fun _ hx => ?_, fun _ hx => ?_⟩
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.max .rfl hinv)
    filter_upwards [hx, h.ne] with i hx hz
    exact (wave_interval hx).trans (by rw [Complex.exp_neg, Complex.exp_log hz, norm_inv])
  · refine .trans (.of_le (.of_forall (norm_nonneg _)) ?_) (.max .rfl h.zupper)
    filter_upwards [hx, h.ne] with i hx hz
    rw [neg_neg]
    exact (wave_interval hx).trans (by rw [Complex.exp_log hz])

variable [NormedSpace ℂ E] {z : ℂ}

omit [NormedSpace ℝ E] in
theorem twisted (hz : z ≠ 0) : Twist (E := E) p z = twist p (-Complex.log z) := by
  funext u
  simp only [Twist, twist, neg_neg, ← Complex.exp_eq_exp_ℂ, Complex.exp_log hz]

theorem complex_drum (hp : 0 < p) : shape (E := E) p z = drum p (-Complex.log z) := by
  funext s
  ext u r
  have he : reel p (-Complex.log z) u = fun x =>
      Complex.exp (-↑((p * x 0) / p) * Complex.log z) • u (p * x 0) (sp x) := by
    funext x
    simp [reel, wave, slope_apply, uncurry_apply, D_time, D_sp, ← Complex.exp_eq_exp_ℂ,
      mul_div_cancel_left₀ _ hp.ne', Complex.real_smul]
  simp only [shape, shapeR, drum, Gauge.pull, he]

end ShapeProof

open ShapeProof Storm Micro

public section

theorem shape_provider [GeometryAPI] [ParaAPI] [ParaPhysAPI] [TorBoxAPI] : ShapeAPI where
  shapeR_rules hp := by rw [periodic, real_drum]; exact rules hp
  shape_rules hp hz := by rw [twisted hz, complex_drum hp]; exact rules hp
  purse h := (price_real h).cost (.of_forall periodic) (.of_forall real_drum)
  fund h := (price_complex h).cost (h.ne.mono twisted) (h.pos.mono complex_drum)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Outward.Exact.shape_provider

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Outward.Exact
