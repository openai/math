module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFiberBd
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFiniteDifference
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsSingle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierTest
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPlancherel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobCBounds
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Stair

This file houses two tools used internally across Fields and Rem:

* The single-stencil telescoping estimate for real superposition, including
  paralinearization remainder. It includes utilities on physical-space smoothing
  and finite derivative bounds on balls.
* A helper for Banach smoothness by finite variations.

Roadmap for telescoping:
`Frame` contains a physical field with r bounded derivatives and a stencil. Smooth
at levels n = 0,1,…, obtaining fields u_n. Write u_{-1} = 0. They converge pointwise
(`tends_cut`), staying in a fiber ball of controlled radius, independent of aperture.
We telescope G(x,u_n(x)). Each step uses the average of a vertical partial evaluated
along a segment between consecutive fields (`split`).

`FiberBd.cb_avg`: such an average inherits k derivative bounds of order 2^{n(k-r)₊},
via scaled chain rule on a graph and differentiation under the integral;
we have polynomial growth in the costs collected in Tab. For chain rule at order k,
all intermediate graph derivatives of order j cost ≤ const · α^j with
α = 2^{n(k-r)₊/k}. The average agrees in sup norm with the vertical partial evaluated
at u up to 2^{-nr} (`gap`).

Subtract the leading paraproducts in the telescoping sum (the bands are u_n-u_{n-1}).
This replaces the averages with errors: average minus coefficient smoothed at level
paraIdx b n. Errors have the same k-th derivative bound, but now sup bound 2^{-0.8nr}.
This gives the scaled C^k bound at dilation 2^n and amplification 2^{-0.8nr}
(`err_scaled`). The estimate for the remainder then follows from our paraproduct machinery
(`solid_mul_band`). See `Frame.rem` for the remainder, `Frame.post_est` for superposition.

All this is elementary and on continuous physical fields; hypotheses on frequency-space
operations checked via `Compat` etc.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

section

/-!
## Telescoping in smooth approximations
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Stair
open scoped Price
variable {d : ℕ}
variable (a : Stub d) {f : X d → ℂ}

/-- Physical low-pass. -/
def cut (n : ℕ) (f : X d → ℂ) := syn (a.low n (fc f))
/-- Also include level -1, identically zero. -/
def past (f : X d → ℂ) : ℕ → X d → ℂ
  | 0 => 0
  | n+1 => cut a n f

theorem test_cut (n : ℕ) (f : X d → ℂ) : Test (cut a n f) :=
  (a.fast_low n (slow_fc f)).test

theorem fc_cut (n : ℕ) (f : X d → ℂ) : fc (cut a n f) = a.low n (fc f) :=
  (a.fast_low n (slow_fc f)).fc_syn

theorem test_past (f : X d → ℂ) : ∀ n, Test (past a f n)
  | 0 => Test.zero
  | n+1 => test_cut a n f

theorem fc_step (n : ℕ) (f : X d → ℂ) :
    fc (fun x => cut a n f x - past a f n x) = a.ana n (fc f) := by
  rw [fc_sub (integrable_μ (test_cut ..).continuous) (integrable_μ (test_past ..).continuous),
    fc_cut]
  cases n with
  | zero => rw [Stub.w_initial, past, (show fc (0 : X d → ℂ) = 0 from fc_zero), sub_zero]
  | succ n => rw [past, fc_cut, Stub.w_next]

theorem cb_fc {k : ℕ} {A : ℝ} (pf : Per f) (hf : Continuous f) (h : CBdD k (fc f) A) :
    CBd k f A :=
  reprD_fc pf hf ▸ h.repr

private theorem cut_error (n : ℕ) {B : ℝ} (pf : Per f) (hf : Continuous f)
    (h : CBdD 0 (fc f - a.low n (fc f)) B) (x : X d) : dist (cut a n f x) (f x) ≤ B := by
  rw [dist_comm, dist_eq_norm]
  refine CBd.le (k := 0)
    (cb_fc (pf.sub (test_cut ..).per) (hf.sub (test_cut ..).continuous) ?_) x
  rwa [fc_sub (integrable_μ hf) (integrable_μ (test_cut ..).continuous), fc_cut]

private theorem approx (pf : Per f) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : X d → ℂ) (B : ℝ), Per g ∧ CBd 1 g B ∧ CBdD 0 (fc g - fc f) ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (pf.uniformContinuous hf) ε hε
  let φ : ContDiffBump (0 : X d) := ⟨δ/2, δ, by positivity, by linarith⟩
  let g := convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hg : ContDiff ℝ ((1 : ℕ):WithTop ℕ∞) g := by
    simpa [g] using (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (n := 1) (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable
  have pg : Per g := by
    intro x k
    unfold g convolution
    apply integral_congr_ae
    filter_upwards with y
    rw [add_sub_right_comm, pf]
  obtain ⟨B, hB⟩ := pg.cBd hg
  refine ⟨g, B, pg, hB, ?_⟩
  rw [← fc_sub (integrable_μ hg.continuous) (integrable_μ hf)]
  refine .of_fc (pg.sub pf) (CBd.zero_iff.mpr ⟨hg.continuous.sub hf, fun x => ?_⟩)
  rw [← dist_eq_norm]
  exact ContDiffBump.dist_normed_convolution_le hf.aestronglyMeasurable
    (fun _ hx => (h hx).le)

theorem tends_cut (pf : Per f) (hf : Continuous f) (x : X d) :
    Tendsto (fun n => cut a n f x) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨C, hC, H⟩ := Stub.low_cb_error d 0 0 le_rfl
  obtain ⟨D, hD, J⟩ := Stub.low_cb_error d 1 0 (by decide)
  obtain ⟨g, B, pg, hg, h⟩ := approx pf hf (ε := ε / 2 / C) (by positivity)
  have ht : Tendsto (fun n : ℕ => D * ((2:ℝ)^n)⁻¹ * B) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    simpa using (h.inv_tendsto_atTop.const_mul D).mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have herr := (J a n _ _ (.of_fc pg hg)).sub (H a n _ _ h)
  rw [Stub.low_sub, sub_sub_sub_comm _ (fc f), sub_sub_cancel] at herr
  refine (cut_error a n pf hf herr x).trans_lt ?_
  simpa [mul_div_cancel₀ _ hC.ne'] using (add_lt_add_left hn (ε / 2))

theorem tends_past (pf : Per f) (hf : Continuous f) (x : X d) :
    Tendsto (fun n => past a f n x) atTop (𝓝 (f x)) :=
  (tendsto_add_atTop_iff_nat 1).mp (tends_cut a pf hf x)

/-- Identify an already-controlled telescoping series. -/
theorem telescope (p : ℕ → X d → ℂ) (B : ℝ)
    (ht : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (hc : ∀ n, Continuous (p n)) (hb : ∀ n x, ‖p n x‖ ≤ B)
    (z : D d) (hz : ∀ k, HasSum (fun n => fc (p (n+1)) k - fc (p n) k) (z k)) :
    fc f - fc (p 0) = z := by
  funext k
  have h : Tendsto (fun n => fc (p n) k) atTop (𝓝 (fc f k)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => ((continuous_wave continuous_const continuous_id').mul (hc n)).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => tendsto_const_nhds.mul (ht x))
    simpa using hb n x
  have hz := (hz k).tendsto_sum_nat
  simp_rw [Finset.sum_range_sub (fun n => fc (p n) k)] at hz
  exact tendsto_nhds_unique (h.sub tendsto_const_nhds) hz

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {j k r : ℕ}

open FiniteDifference

theorem norm_pds {g : X d → E} {x : X d} (w : List (Fin d)) (hg : CAt w.length g x) :
    ‖pds w g x‖ ≤ ‖iteratedFDeriv ℝ w.length g x‖ := by
  rw [pds_eq_iter w hg]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp [axis_pi, Pi.norm_single]

private theorem slope {N : ℝ} (hN : 1 ≤ N) (k r : ℕ) :
    ∃ t : ℝ, 1 ≤ t ∧ t^k = N^(k-r) ∧ ∀ j ≤ k, N^(j-r) ≤ t^j := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact ⟨1, le_rfl, by simp, by simp⟩
  let t := N ^ (((k-r:ℕ):ℝ)/k)
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hk' : 0 < (k:ℝ) := by positivity
  refine ⟨t, Real.one_le_rpow hN (by positivity), ?_, fun j hj => ?_⟩
  · unfold t
    rw [← Real.rpow_mul_natCast hN0.le, div_mul_cancel₀ _ hk'.ne', Real.rpow_natCast]
  · unfold t
    rw [← Real.rpow_mul_natCast hN0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN (by price only [hk', hj])

variable {g : X d × E → F} {R L : ℝ}

def chargeK (d k : ℕ) : ℝ := (k.factorial:ℝ) * factor (X d)^k

private theorem fac_one (d : ℕ) : 1 ≤ factor (X d) := le_max_left ..

theorem charge_one (d k : ℕ) : 1 ≤ chargeK d k :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos k)
    (one_le_pow₀ (fac_one _))

private theorem pds_id_le (w : List (Fin d)) (hw : 1 ≤ w.length) (x : X d) :
    ‖pds w id x‖ ≤ 1 := by
  cases w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton w i =>
    rw [pds_append, show pds [i] (id : X d → X d) = fun _ => axis (X d) i from
      funext fun _ => pd_id i]
    exact ((CBd.const _).bound w le_rfl x).trans (by simp [axis_pi, Pi.norm_single])

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FiberBd.graph (h : FiberBd k g R L) (r : ℕ) {N A : ℝ}
    (hN : 1 ≤ N) (hA : 1 ≤ A)
    (u : X d → E) (hu : ∀ j ≤ k, CBd j u (A * N^(j-r)))
    (x : X d) (hx : ‖u x‖ ≤ R) {m : ℕ} (hm : m ≤ k) :
    ‖iteratedFDeriv ℝ m (fun x => g (x, u x)) x‖ ≤ chargeK d k * A^k * L * N^(k-r) := by
  obtain ⟨t, ht, htk, hj⟩ := slope hN k r
  have hc := (hu k le_rfl).reg
  refine le_trans (norm_iteratedFDeriv_comp_le h.reg (contDiff_id.prodMk hc)
    (show (m : ℕ∞ω) ≤ k by exact_mod_cast hm) x
    (fun j hj => h.bound j (hj.trans hm) _ hx) (D := factor (X d) * (A*t)) ?_) ?_
  -- Estimate the input jet via coordinate partials.
  · intro j hj0 hjm
    have hjk := hjm.trans hm
    have hu' := hu j hjk
    have h1 : 1 ≤ A * N^(j-r) := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hN)
    refine le_trans (iter_bound (contDiff_id.prodMk hu'.reg).contDiffAt
      (zero_le_one.trans h1) ?_) ?_
    · intro w hw
      rw [pds_prod w contDiff_id.contDiffAt (by rw [hw]; exact hu'.reg.contDiffAt)]
      exact max_le ((pds_id_le w (by omega) x).trans h1) (hu'.bound _ hw.le _)
    · rw [mul_pow, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans (fac_one _)) _)
      exact mul_le_mul (le_self_pow₀ hA (by omega)) (hj j hjk) (by positivity) (by positivity)
  · have hD := one_le_mul_of_one_le_of_one_le (fac_one d)
      (one_le_mul_of_one_le_of_one_le hA ht)
    have hL := (norm_nonneg _).trans (h.val (x, u x) hx)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.factorial_le hm)) hL) (pow_le_pow_right₀ hD hm)
      (pow_nonneg (zero_le_one.trans hD) _) (by positivity)).trans ?_
    rw [mul_pow, mul_pow, htk]
    unfold chargeK
    exact le_of_eq (by ring)

/-- Average along a path of fields. -/
def avg (g : X d × E → F) (u : ℝ → X d → E) (x : X d) :=
  ∫ t in (0:ℝ)..1, g (x, u t x)

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FiberBd.cb_avg [CompleteSpace F] (h : FiberBd k g R L)
    (r : ℕ) {N A : ℝ} (hN : 1 ≤ N) (hA : 1 ≤ A)
    (u : ℝ → X d → E) (hu : ContDiff ℝ k (Function.uncurry u))
    (hj : ∀ j ≤ k, ∀ t ∈ Icc (0:ℝ) 1, CBd j (u t) (A * N^(j-r)))
    (hx : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, ‖u t x‖ ≤ R) :
    CBd k (avg g u) (chargeK d k * A^k * L * N^(k-r)) := by
  have hJ (j : ℕ) (hjk : j ≤ k) (x : X d) (t : ℝ) :
      Joint j (fun t x => g (x, u t x)) t x :=
    joint_of_contDiffAt ((h.reg.comp (contDiff_snd.prodMk hu)).of_le
      (by exact_mod_cast hjk)).contDiffAt
  have hc : ContDiff ℝ k (avg g u) :=
    contDiff_iff_contDiffAt.mpr fun x => contDiffAt_intervalIntegral fun t _ => hJ k le_rfl x t
  refine ⟨hc, fun w hw x => (norm_pds w ((hc.of_le (by exact_mod_cast hw)).contDiffAt)).trans ?_⟩
  unfold avg
  rw [iteratedFDeriv_intervalIntegral (fun t _ => hJ _ hw x t)]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := chargeK d k * A^k * L * N^(k-r)) ?_) ?_
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := (uIcc_of_le (zero_le_one (α := ℝ))) ▸ (uIoc_subset_uIcc ht)
    exact h.graph r hN hA _ (fun j hj' => hj j hj' t ht') x (hx t ht' x) hw
  · rw [sub_zero, abs_one, mul_one]

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FiberBd.cb [CompleteSpace F] (h : FiberBd k g R L) {A : ℝ} (hA : 1 ≤ A)
    {u : X d → E} (hu : CBd k u A) (hx : ∀ x, ‖u x‖ ≤ R) :
    CBd k (fun x => g (x, u x)) (chargeK d k * A^k * L) := by
  have ht := h.cb_avg k (N := 1) le_rfl hA (fun _ => u) (hu.reg.comp contDiff_snd)
    (fun j hj _ _ => by simpa using hu.lower hj) (fun _ _ => hx)
  unfold avg at ht
  simpa using ht

theorem fderiv_per (hp : ∀ y, Per fun x => g (x, y)) (y : E) :
    Per fun x => fderiv ℝ g (x, y) := by
  intro x i
  refine ContinuousLinearMap.ext fun v => ?_
  simpa only [iteratedFDeriv_one_apply] using DFunLike.congr_fun (per_jet hp y 1 x i) (fun _ => v)

variable {ι : Type} [Fintype ι]
  {G : X d × (ι → ℝ) → ℝ}

theorem per_vert (hp : BasePer G) (i : ι) : BasePer (vert i G) := by
  classical
  intro y x k
  unfold vert pd
  exact DFunLike.congr_fun (fderiv_per hp y x k) _

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FiberBd.partial (h : FiberBd (k+1) G R L) (i : ι) :
    FiberBd k (vert i G) R L := by
  classical
  have hd : ContDiff ℝ k (fderiv ℝ G) := h.reg.fderiv_right (by simp)
  refine ⟨per_vert h.per i, hd.clm_apply contDiff_const, fun j hj z hz => ?_⟩
  refine le_trans (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt
    (by exact_mod_cast hj)) ?_
  simpa [Prod.norm_def, axis_pi, Pi.norm_single, norm_iteratedFDeriv_fderiv] using
    h.bound (j+1) (by omega) z hz

theorem diff_vert (z : X d × (ι → ℝ)) (y : ι → ℝ) :
    fderiv ℝ G z (0, y) = ∑ i, vert i G z * y i := by
  classical
  have e : (0, y) = ∑ i, y i • axis (X d × (ι → ℝ)) (Sum.inr i) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum, Prod.smul_snd, axis_inr]
      exact (Axes.expansion y).symm
  rw [e, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm, vert, pd]

variable {u v : X d → ι → ℝ}

def mix (u v : X d → E) (t : ℝ) (x : X d) :=
  AffineMap.lineMap (u x) (v x) t

theorem split (h : FiberBd (k+1) G R L) (u v : X d → ι → ℝ) (x : X d) :
    G (x, v x) - G (x, u x) =
      ∑ i, avg (vert i G) (mix u v) x * (v x i - u x i) := by
  let P := fun t => (x, mix u v t x)
  have hdP (t) : HasDerivAt P (0, v x-u x) t :=
    (hasDerivAt_const _ _).prodMk AffineMap.hasDerivAt_lineMap
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
  have hd (t : ℝ) : HasDerivAt (G ∘ P)
      (∑ i, vert i G (P t) * (v x i - u x i)) t := by
    rw [← diff_vert]
    exact (h.reg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hdP t)
  have hi (i) : Continuous fun t => vert i G (P t) * (v x i - u x i) :=
    ((h.partial i).reg.continuous.comp hc).mul continuous_const
  have HH := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => hd t)
    ((continuous_finsetSum _ (fun i _ => hi i)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hi i).intervalIntegrable _ _)] at HH
  simp only [intervalIntegral.integral_mul_const] at HH
  simpa [P, mix, avg] using HH.symm

def unitStub (d : ℕ) : Stub d := ⟨0, 1, zero_lt_one, by simp⟩

/-- Two endpoint bounds suffice to get full scaled control. -/
theorem scaled (d k : ℕ) :
    ∃ C > (0:ℝ), ∃ P > (0:ℝ), ∀ n : ℕ, ∀ ⦃u : D d⦄ ⦃A B⦄,
      CBdD 0 u A → CBdD k u ((2^n)^k * B) → ScaledC k (2^n) u (C*A + P*B) := by
  obtain ⟨C, hC, H⟩ := Stub.smooth_cb d 0 k
  obtain ⟨D, hD, J⟩ := Stub.low_scaled_error d k
  refine ⟨C, zero_lt_one.trans_le hC, D, hD, fun n u A B h0 hk j hj => ?_⟩
  have lo := H (unitStub d) n (T := 1) (N := 2^n) le_rfl (by positivity)
    (by simp [unitStub]) h0 j hj
  rw [Nat.sub_zero, one_pow, mul_one] at lo
  have hi := J (unitStub d) n hk j hj
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_left_comm _ D,
    inv_mul_cancel_left₀ (by positivity)] at hi
  simpa only [sub_sub_cancel, mul_add] using lo.sub hi

theorem cb_past (d r k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : Stub d) ⦃T : ℝ⦄, 1 ≤ T → a.r⁻¹ ≤ T →
      ∀ ⦃f : X d → ℂ⦄ ⦃U⦄, Per f → CBd r f U → ∀ n m, m ≤ n+1 → ∀ j ≤ k,
        CBd j (past a f m) (C * T^k * U * (2^n)^(j-r)) := by
  obtain ⟨C, hC, H⟩ := Stub.smooth_cb d r k
  refine ⟨C, hC, fun a T hT ha f U pf hf n m hm j hj => ?_⟩
  cases m with
  | zero =>
    have := hf.nonneg
    exact CBd.zero.mono (by positivity)
  | succ m =>
    rw [past, mul_comm]
    refine cb_fc (test_cut ..).per (test_cut ..).continuous ?_
    rw [fc_cut]
    refine H a m hT (by positivity) ?_ (.of_fc pf hf) j hj
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul ha (pow_le_pow_right₀ one_le_two (Nat.le_of_succ_le_succ hm))
      (by positivity) (by positivity)

def pad (d : ℕ) := (cb_past d 0 0).choose

theorem pad_one (d : ℕ) : 1 ≤ pad d := (cb_past d 0 0).choose_spec.1

theorem past_bound {r : ℕ} {U : ℝ} (pf : Per f) (hf : CBd r f U) (n : ℕ) (x : X d) :
    ‖past a f n x‖ ≤ pad d * U := by
  have h := (cb_past d 0 0).choose_spec.2 a (le_max_left ..) (le_max_right ..) pf
    (hf.lower (Nat.zero_le _)) n n n.le_succ 0 le_rfl
  rw [pow_zero, mul_one, Nat.sub_zero, pow_zero, mul_one] at h
  exact h.le x

/-! ### Real fields -/

def coil (u : X d → ι → ℝ) (i : ι) (x : X d) : ℂ := u x i

def strand (u : X d → ι → ℝ) (n : ℕ) (x : X d) (i : ι) : ℝ :=
  (past a (coil u i) n x).re

theorem cb_re {A : ℝ} (h : CBd k f A) : CBd k (fun x => (f x).re) A := by
  simpa using h.clm Complex.reCLM

theorem cb_coe {u : X d → ℝ} {A : ℝ} (h : CBd k u A) :
    CBd k (fun x => (u x : ℂ)) A := by
  simpa using h.clm Complex.ofRealCLM

theorem cb_coil {A : ℝ} (h : CBd k u A) (i : ι) : CBd k (coil u i) A :=
  cb_coe ((CBd.pi_iff.mp h).2 i)

section
omit [Fintype ι]

theorem per_coil (h : Per u) (i : ι) : Per (coil u i) := by
  intro x k; simp only [coil, h x k]

theorem strand_zero (u : X d → ι → ℝ) : strand a u 0 = 0 := rfl

theorem coil_strand (u : X d → ι → ℝ) (i : ι) (n : ℕ) :
    coil (strand a u n) i = past a (coil u i) n := by
  funext x; cases n with
  | zero => simp [past, coil, strand_zero]
  | succ n =>
    apply ofReal_synr
    rw [Stub.conjD_low, ← fc_conj]
    simp [coil]
    rfl

theorem strand_per (u : X d → ι → ℝ) (n : ℕ) : Per (strand a u n) := by
  intro x k; funext i
  exact congrArg Complex.re ((test_past _ _ _).per x k)

end

omit [Fintype ι] in
theorem tends_strand (pu : Per u) (hu : Continuous u) (x : X d) :
    Tendsto (fun n => strand a u n x) atTop (𝓝 (u x)) := by
  refine tendsto_pi_nhds.mpr (fun i => ?_)
  exact (Complex.continuous_re.tendsto _).comp (tends_past a (per_coil pu i)
    (Complex.continuous_ofReal.comp ((continuous_apply _).comp hu)) x)

def path (u : X d → ι → ℝ) (n : ℕ) :=
  mix (strand a u n) (strand a u (n+1))

theorem strand_smooth (u : X d → ι → ℝ) (n : ℕ) : ContDiff ℝ k (strand a u n) := by
  refine contDiff_pi.mpr (fun i => ?_)
  exact Complex.reCLM.contDiff.comp ((test_past _ (coil u i) _).reg.of_le
    (by exact_mod_cast le_top))

theorem path_smooth (u : X d → ι → ℝ) (n : ℕ) :
    ContDiff ℝ k (Function.uncurry (path a u n)) := by
  unfold Function.uncurry path mix
  simp only [AffineMap.lineMap_apply_module]
  exact ((contDiff_const.sub contDiff_fst).smul ((strand_smooth ..).comp contDiff_snd)).add
    (contDiff_fst.smul ((strand_smooth ..).comp contDiff_snd))

variable {U : ℝ}

theorem strand_bound (pu : Per u) (hu : CBd r u U) (n : ℕ) (x : X d) :
    ‖strand a u n x‖ ≤ pad d * U := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans (pad_one d)) hu.nonneg)).mpr
    (fun i => ?_)
  exact (Complex.abs_re_le_norm _).trans (past_bound a (per_coil pu i) (cb_coil hu i) n x)

theorem path_bound (pu : Per u) (hu : CBd r u U) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (x : X d) : ‖path a u n t x‖ ≤ pad d * U := by
  rw [← mem_closedBall_zero_iff]
  exact (convex_closedBall ..).lineMap_mem
    (mem_closedBall_zero_iff.mpr (strand_bound a pu hu n x))
    (mem_closedBall_zero_iff.mpr (strand_bound a pu hu (n+1) x)) ht

private theorem past_close (d r : ℕ) :
    ∃ C > (0:ℝ), ∀ (a : Stub d) ⦃f : X d → ℂ⦄ ⦃U⦄, Per f → CBd r f U →
      ∀ n m, n ≤ m → ∀ x, dist (past a f m x) (f x) ≤ C * ((2^n)⁻¹)^r * U := by
  obtain ⟨C, hC, H⟩ := Stub.low_cb_error d r 0 (Nat.zero_le _)
  refine ⟨(C+1)*2^r, by positivity, fun a f U pf hf n m hm x => ?_⟩
  cases m with
  | zero =>
    obtain rfl : n = 0 := by omega
    simp only [past, Pi.zero_apply, dist_zero, pow_zero, inv_one, one_pow, mul_one]
    exact (hf.le x).trans (le_mul_of_one_le_left hf.nonneg
      (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) (one_le_pow₀ one_le_two)))
  | succ m =>
    have h := cut_error a m pf hf.continuous (H a m _ _ (.of_fc pf hf)) x
    rw [Nat.sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hf.nonneg)
    rw [mul_assoc (C+1), ← mul_pow]
    refine mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity) (by positivity)
    price +logs only [hm]

theorem path_close (d r : ℕ) :
    ∃ C > (0:ℝ), ∀ (a : Stub d) ⦃u : X d → ι → ℝ⦄ ⦃U⦄, Per u → CBd r u U →
      ∀ n t, t ∈ Icc (0:ℝ) 1 → ∀ x,
      ‖path a u n t x - u x‖ ≤ C * ((2^n)⁻¹)^r * U := by
  obtain ⟨C, hC, H⟩ := past_close d r
  refine ⟨C, hC, fun a u U pu hu n t ht x => ?_⟩
  have hU := hu.nonneg
  have hc (m : ℕ) (hm : n ≤ m) : dist (strand a u m x) (u x) ≤ C * ((2^n)⁻¹)^r * U := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    exact (Complex.abs_re_le_norm (past a (coil u i) m x - coil u i x)).trans
      ((dist_eq_norm _ _).ge.trans (H a (per_coil pu i) (cb_coil hu i) n m hm x))
  rw [← dist_eq_norm]
  exact (convex_closedBall ..).lineMap_mem (hc n le_rfl) (hc _ n.le_succ) ht

private theorem cb_mix {A : ℝ} {u v : X d → E}
    (hu : CBd k u A) (hv : CBd k v A) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    CBd k (mix u v t) A := by
  unfold mix
  simp only [AffineMap.lineMap_apply_module]
  exact ((hu.const_smul (1-t)).add (hv.const_smul t)).mono (by
    rw [Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), ← add_mul,
      sub_add_cancel, one_mul])

open Bill

/-- Data and costs for one stencil, before introducing the nonlinearity. -/
structure Frame (d r : ℕ) (ι : Type) [Fintype ι] where
  u : X d → ι → ℝ
  a : Stub d
  b : ℕ
  U : ℝ
  t : Tab
  pu : Per u
  hu : CBd r u U
  aperture : a.r⁻¹ ≤ t 0
  coarse : 2^b ≤ t 0
  low : U ≤ t 0

namespace Frame

variable (p : Frame d r ι)

theorem U0 : 0 ≤ p.U := p.hu.nonneg

def radius := pad d * p.U

theorem in_ball (x : X d) : ‖p.u x‖ ≤ p.radius :=
  (p.hu.le x).trans (le_mul_of_one_le_left p.U0 (pad_one d))

theorem nn (hg : FiberBd k G p.radius L) : 0 ≤ L :=
  (norm_nonneg _).trans (hg.val (0, p.u 0) (p.in_ball 0))

def post (G : X d × (ι → ℝ) → ℝ) (x : X d) : ℂ := G (x, p.u x)

theorem per_post (hp : BasePer G) : Per (p.post G) := by
  intro x i; simp only [post, p.pu x i, hp (p.u x) x i]

def cost (d k : ℕ) : Bill :=
  charge (zero_lt_one.trans_le (charge_one d k)) * fee 0 ^ k

theorem cb_post (hg : FiberBd r G p.radius L) :
    CBd r (p.post G) (cost d r p.t * L) :=
  cb_coe (hg.cb (p.t.one_le 0) (p.hu.mono p.low) p.in_ball)

def slopeFn (G : X d × (ι → ℝ) → ℝ) (n : ℕ) (x : X d) : ℂ :=
  Complex.ofReal (avg G (path p.a p.u n) x)

theorem per_slope (hp : BasePer G) (n : ℕ) : Per (p.slopeFn G n) := by
  intro x i
  simp only [slopeFn, avg, path, mix, strand_per p.a p.u _ x i]
  simp_rw [show ∀ y, G (x+step i, y) = G (x, y) from fun y => hp y x i]

theorem path_cb (d r k : ℕ) :
    ∃ C : Bill, ∀ p : Frame d r ι, 1 ≤ C p.t ∧ ∀ n j, j ≤ k → ∀ t ∈ Icc (0:ℝ) 1,
      CBd j (path p.a p.u n t) (C p.t * (2^n)^(j-r)) := by
  obtain ⟨C, hC, H⟩ := cb_past d r k
  refine ⟨charge (zero_lt_one.trans_le hC) * fee 0^k * fee 0, fun p => ?_⟩
  simp only [Bill.mul_apply, charge_apply, Bill.pow_apply, fee_apply]
  refine ⟨one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (p.t.one_le 0))) (p.t.one_le 0), ?_⟩
  intro n j hj t ht
  have ht0 := p.t.pos 0
  have hc (m) (hm : m ≤ n+1) : CBd j (strand p.a p.u m)
      (C * p.t 0 ^ k * p.t 0 * (2^n)^(j-r)) :=
    CBd.pi_iff.mpr ⟨by positivity, fun i => cb_re (H p.a (p.t.one_le 0) p.aperture
      (per_coil p.pu i) (cb_coil (p.hu.mono p.low) i) n m hm j hj)⟩
  exact cb_mix (hc n n.le_succ) (hc (n+1) le_rfl) ht

theorem cb_slope (d r k : ℕ) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L⦄, FiberBd k G p.radius L → ∀ n,
      CBd k (p.slopeFn G n) (C p.t * L * (2^n)^(k-r)) := by
  obtain ⟨B, H⟩ := path_cb (ι := ι) d r k
  refine ⟨charge (zero_lt_one.trans_le (charge_one d k)) * B^k, fun p G L hg n => ?_⟩
  exact cb_coe (hg.cb_avg r (one_le_pow₀ one_le_two) (H p).1 _
    (path_smooth _ _ _) ((H p).2 n) (fun _ ht => path_bound p.a p.pu p.hu _ ht))

private theorem avg_le (f : ℝ → ℝ) (hf : Continuous f) (y C : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ‖f t - y‖ ≤ C) :
    ‖(∫ t in (0:ℝ)..1, f t) - y‖ ≤ C := by
  rw [show y = ∫ _t in (0:ℝ)..1, y by simp,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => h t ((uIcc_of_le (zero_le_one (α := ℝ))).subset (uIoc_subset_uIcc ht)))

theorem gap (d r : ℕ) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L⦄, FiberBd 1 G p.radius L → ∀ n x,
      ‖p.slopeFn G n x - p.post G x‖ ≤ C p.t * L * ((2^n)⁻¹)^r := by
  obtain ⟨C, hC, H⟩ := path_close (ι := ι) d r
  refine ⟨charge hC * fee 0, fun p G L hg n x => ?_⟩
  have hc : Continuous (fun t => G (x, path p.a p.u n t x)) := by
    refine hg.reg.continuous.comp (continuous_const.prodMk ?_)
    exact AffineMap.lineMap_continuous
  unfold slopeFn avg post
  rw [← Complex.ofReal_sub, Complex.norm_real]
  refine avg_le _ hc _ _ (fun t ht => ?_)
  refine (hg.lip le_rfl x (path_bound p.a p.pu p.hu n ht x) (p.in_ball x)).trans
    ((mul_le_mul_of_nonneg_left (H p.a p.pu (p.hu.mono p.low) n t ht x) (p.nn hg)).trans ?_)
  rw [Bill.mul_apply, charge_apply, fee_apply]
  exact le_of_eq (by ring)

def err (G : X d × (ι → ℝ) → ℝ) (n : ℕ) : D d :=
  fc (p.slopeFn G n) - p.a.low (paraIdx p.b n) (fc (p.post G))

private theorem top (d r k : ℕ) (hr : r ≤ k) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L⦄, FiberBd k G p.radius L → ∀ n,
      CBdD k (p.err G n) (C p.t * L * (2^n)^(k-r)) := by
  obtain ⟨B, H⟩ := cb_slope (ι := ι) d r k
  obtain ⟨C, J⟩ := Stub.para_cb d r k
  refine ⟨B + C * cost d r, fun p G L hg n => ?_⟩
  rw [Bill.add_apply, add_mul, add_mul, Bill.mul_apply, mul_assoc (C.val _) _ L]
  have hc := p.cb_post (hg.lower hr)
  refine (CBdD.of_fc (p.per_slope hg.per n) (H p hg n)).sub
    ((J _ _ p.aperture _ p.coarse (.of_fc (p.per_post hg.per) hc) n k le_rfl).mono ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (C.nonneg _) hc.nonneg)
  exact pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_self_of_one_le (one_le_pow₀ one_le_two) (by norm_num)) _

private def gain (r n : ℕ) : ℝ := ((2:ℝ)^n)^(-(0.8*(r:ℝ)))

private theorem early (r n : ℕ) : (((2:ℝ)^n)⁻¹)^r ≤ gain r n := by
  unfold gain
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)

private theorem sup (d r k : ℕ) (hr : r ≤ k) (h1 : 1 ≤ k) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L⦄, FiberBd k G p.radius L → ∀ n,
      CBdD 0 (p.err G n) (C p.t * L * gain r n) := by
  obtain ⟨_, HS⟩ := cb_slope (ι := ι) d r k
  obtain ⟨B, H⟩ := gap (ι := ι) d r
  obtain ⟨C, hC, J⟩ := Stub.para_cb_error d r 0 (Nat.zero_le _)
  refine ⟨B + charge hC * cost d r, fun p G L hg n => ?_⟩
  simp only [Bill.add_apply, Bill.mul_apply, charge_apply, add_mul]
  have hp := p.cb_post (hg.lower hr)
  have hs := HS p hg n
  unfold err
  rw [← sub_add_sub_cancel _ (fc (p.post G))]
  apply CBdD.add
  · rw [← fc_sub (integrable_μ hs.continuous) (integrable_μ hp.continuous)]
    exact .of_fc ((p.per_slope hg.per n).sub (p.per_post hg.per)) (CBd.zero_iff.mpr
      ⟨hs.continuous.sub hp.continuous, fun x => (H p (hg.lower h1) n x).trans
        (mul_le_mul_of_nonneg_left (early ..) (mul_nonneg (B.nonneg _) (p.nn hg)))⟩)
  · simpa [gain, mul_assoc] using J p.a p.b (.of_fc (p.per_post hg.per) hp) n

private theorem err_scaled (d r k : ℕ) (hr : r ≤ k) (h1 : 1 ≤ k) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L⦄, FiberBd k G p.radius L → ∀ n,
      ScaledC k (2^n) (p.err G n) (gain r n * (C p.t * L)) := by
  obtain ⟨P, HP⟩ := top (ι := ι) d r k hr
  obtain ⟨Q, HQ⟩ := sup (ι := ι) d r k hr h1
  obtain ⟨C, hC, D, hD, H⟩ := scaled d k
  refine ⟨charge hC * Q + charge hD * P, fun p G L hg n => ?_⟩
  rw [Bill.add_apply, Bill.mul_apply, Bill.mul_apply, charge_apply, charge_apply,
    mul_comm (gain ..), add_mul, add_mul, mul_assoc C, mul_assoc D, mul_assoc C, mul_assoc D]
  refine H n (HQ p hg n) ((HP p hg n).mono ?_)
  rw [mul_left_comm ((2^n)^k)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.nonneg _) (p.nn hg))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (early ..) (by positivity))
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel hr]

def sig (i : ι) := fc (coil p.u i)
def freq (G : X d × (ι → ℝ) → ℝ) (i : ι) := fc (p.post (vert i G))

def liftPath (G : X d × (ι → ℝ) → ℝ) (n : ℕ) (x : X d) : ℂ :=
  G (x, strand p.a p.u n x)

def crumb (G : X d × (ι → ℝ) → ℝ) (i : ι) (n : ℕ) :=
  mulD (p.err (vert i G) n) (p.a.ana n (p.sig i))

theorem lift_cont (hg : FiberBd k G p.radius L) (n : ℕ) :
    Continuous (p.liftPath G n) :=
  Complex.continuous_ofReal.comp (hg.reg.continuous.comp
    (continuous_id'.prodMk ((strand_smooth (k := 0) _ _ _).continuous)))

theorem step (hg : FiberBd (k+1) G p.radius L) (n : ℕ) :
    fc (p.liftPath G (n+1)) - fc (p.liftPath G n) =
      ∑ i, (p.crumb G i n + p.a.piece p.b (p.freq G i) (p.sig i) n) := by
  let w (i) (x) := cut p.a n (coil p.u i) x - past p.a (coil p.u i) n x
  have hw (i) : Test (w i) := (test_cut ..).sub (test_past ..)
  have e : (fun x => p.liftPath G (n+1) x - p.liftPath G n x) =
      fun x => ∑ i, p.slopeFn (vert i G) n x * w i x := by
    funext x
    unfold liftPath
    rw [← Complex.ofReal_sub, split hg, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_sub]
    refine congrArg (p.slopeFn (vert i G) n x * ·) ?_
    change coil (strand p.a p.u (n+1)) i x - coil (strand p.a p.u n) i x = _
    rw [coil_strand, coil_strand]; rfl
  obtain ⟨_, H⟩ := cb_slope (ι := ι) d r k
  have hc (i) := (H p (hg.partial i) n).continuous
  rw [← fc_sub (integrable_μ (p.lift_cont hg _)) (integrable_μ (p.lift_cont hg _)), e,
    fc_sum (f := fun i x => p.slopeFn (vert i G) n x * w i x) _
      (fun i _ => integrable_μ ((hc i).mul (hw i).continuous))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ha := p.a.w_fast n (slow_fc (coil p.u i))
  rw [fc_mul_test (integrable_μ (hc i)) (hw i), show fc (w i) = p.a.ana n (p.sig i) from
    fc_step p.a n (coil p.u i)]
  unfold crumb err Stub.piece freq sig
  rw [sub_mulD ((slow_fc _).compat ha)
    ((p.a.fast_low _ (slow_fc _)).slow.compat ha), sub_add_cancel]

def bulk (G : X d × (ι → ℝ) → ℝ) :=
  ∑ i : ι, p.a.para p.b (p.freq G i) (p.sig i)

def diff (G : X d × (ι → ℝ) → ℝ) :=
  fc (p.post G) - fcr (fun x => G (x, 0))

theorem recover (hg : FiberBd (k+1) G p.radius L)
    (hc : ∀ i l, Summable (fun n => p.crumb G i n l)) :
    p.diff G - p.bulk G = ∑ i, (fun l => ∑' n, p.crumb G i n l) := by
  rw [sub_eq_iff_eq_add]
  refine telescope (p.liftPath G) L (fun x => ?_) (p.lift_cont hg) (fun n x => ?_) _ (fun l => ?_)
  · exact (Complex.continuous_ofReal.tendsto _).comp ((hg.reg.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tends_strand p.a p.pu p.hu.continuous x)))
  · unfold liftPath
    rw [Complex.norm_real]
    exact hg.val _ (strand_bound p.a p.pu p.hu n x)
  · unfold bulk
    simp_rw [← Pi.sub_apply, p.step hg, Pi.add_apply, Finset.sum_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact hasSum_sum (fun i _ => (hc i l).hasSum.add (p.a.piece_hasSum p.b
      (slow_fc (p.post _)) (slow_fc _) l))

def count (ι : Type) [Fintype ι] : Bill :=
  charge (by positivity : (0:ℝ) < Fintype.card ι + 1)

private theorem sum_cost (s : ℝ) (C : Bill) {L A : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A)
    {y : ι → D d} (h : ∀ i, (tor d).Bd s (y i) (C p.t * L * A)) :
    (tor d).Bd s (∑ i, y i) ((count ι * C : Bill) p.t * L * A) := by
  refine (HScale.bd_sum (fun i _ => h i)).mono ?_
  have := C.pos p.t
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, count,
    Bill.mul_apply, charge_apply, ge_iff_le]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Remainder estimate in one stencil. -/
theorem rem (d r k : ℕ) (s : ℝ) (hs : 0 < s) (hr : r ≤ k)
    (ht : s + 0.8*r < k) :
    ∃ C : Bill, ∀ (p : Frame d r ι) ⦃G L A⦄, FiberBd (k+1) G p.radius L → 0 ≤ A →
      (∀ i, (tor d).Bd s (p.sig i) A) →
      (tor d).Bd (s + 0.8*r) (p.diff G - p.bulk G) (C p.t * L * A) := by
  obtain ⟨P, HP⟩ := Stub.solid_mul_band d k s _ 1 ⟨zero_le_one, le_rfl⟩ (by price only [hs]) ht
  obtain ⟨Q, HQ⟩ := err_scaled (ι := ι) d r k hr (by price only [ht, hs])
  refine ⟨count ι * (P*Q), fun p G L A hg hA hu => ?_⟩
  have hc (i) : Solid (s+0.8*r) (p.crumb G i) ((P*Q : Bill) p.t * L * A) := by
    rw [Bill.mul_apply, mul_assoc (P.val _) (Q.val _)]
    refine HP p.t p.a p.aperture (mul_nonneg (Q.nonneg _) (p.nn hg)) (fun n => ?_) (hu i)
    rw [Real.rpow_one, show s - (s+0.8*r) = -(0.8*r) by ring]
    exact HQ p (hg.partial i) n
  rw [p.recover hg (fun i => (hc i).summable)]
  exact sum_cost p _ _ (p.nn hg) hA (fun i => (hc i).bd)

theorem post_est (d k : ℕ) (s : ℝ) (hs : 0 < s) (ht : s < k) :
    ∃ C : Bill, ∀ (p : Frame d 0 ι) ⦃G L A⦄, FiberBd (k+1) G p.radius L → 0 ≤ A →
      (∀ i, (tor d).Bd s (p.sig i) A) → (tor d).Bd s (p.diff G) (C p.t * L * A) := by
  obtain ⟨P, HP⟩ := rem (ι := ι) d 0 k s hs (Nat.zero_le _) (by simpa)
  simp only [Nat.cast_zero, mul_zero, add_zero] at HP
  obtain ⟨Q, HQ⟩ := Stub.bd_para d s
  refine ⟨P + count ι * (Q * cost d 0), fun p G L A hg hA hu => ?_⟩
  rw [← sub_add_cancel (p.diff G) (p.bulk G), Bill.add_apply, add_mul, add_mul]
  refine (HP p hg hA hu).add (p.sum_cost _ _ (p.nn hg) hA (fun i => ?_))
  rw [Bill.mul_apply, mul_assoc (Q.val _) ((cost d 0).val _)]
  exact HQ p.t p.a p.aperture p.b p.coarse
    (.of_fc (p.per_post (hg.partial i).per) (p.cb_post ((hg.partial i).lower (Nat.zero_le _))))
    (hu i)

end Frame

end Stair
end

namespace Stair
open Set
variable {d k : ℕ} {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : X d × E → F} {R L : ℝ}

/-! ## Loose ends of both telescoping applications -/

def baseCost (d m : ℕ) := ((d:ℝ)+1)^m * chargeK d m

/-- Undifferenced term, at zero field. -/
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.FiberBd.base {f : X d × E → ℝ} (hf : FiberBd k f R L) (hR : 0 ≤ R)
    {C : ℝ} (hC : baseCost d k ≤ C) {s : ℝ} (hs : s ≤ k) :
    (tor d).Bd s (fcr (fun x => f (x, 0))) (C*L) := by
  refine (HScale.Bd.lower ?_ hs).mono (mul_le_mul_of_nonneg_right hC (hf.nn hR))
  have h := hf.cb le_rfl (CBd.zero.mono zero_le_one) (fun _ => by simpa)
  simpa [baseCost, fcr, mul_assoc] using
    (CBdD.of_fc (fun x k => congrArg Complex.ofReal (hf.per 0 x k)) (cb_coe h)).bd

/-- Factor out costs at radius U and at zero with one constant; allow
change of radius and high norm by a fixed D (coordinate comparison). -/
theorem budget (P : Bill) (d m : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    ∃ (N : ℕ) (C : ℝ), 1 ≤ C ∧ baseCost d m ≤ C ∧
      ∀ (z : Tab) ⦃U L⦄, 0 ≤ U → 0 ≤ L →
        pad d * (D*U) ≤ C*U ∧
        ∃ t : Tab, (∀ i, z i ≤ t i) ∧ D*U ≤ t 0 ∧
          ∀ ⦃A⦄, 0 ≤ A →
            P t * L * (D*A) ≤ C * L * (z N * (1+U))^N * A := by
  obtain ⟨N, K, _, H⟩ := P.poly
  let c := max (pad d * D) (baseCost d m)
  have hp : pad d * D ≤ c := le_max_left ..
  refine ⟨N, max c (K*D^N*D),
    ((one_le_mul_of_one_le_of_one_le (pad_one d) hD).trans hp).trans (le_max_left ..),
    (le_max_right ..).trans (le_max_left ..), fun z U L hu hl => ?_⟩
  rw [← mul_assoc]
  have h := one_le_mul_of_one_le_of_one_le hD (le_add_of_nonneg_right hu)
  let t : Tab := ⟨fun i => z i * (D*(1+U)),
    fun i => one_le_mul_of_one_le_of_one_le (z.one_le i) h,
    fun _ _ hij => mul_le_mul_of_nonneg_right (z.mono hij) (zero_le_one.trans h)⟩
  refine ⟨mul_le_mul_of_nonneg_right (hp.trans (le_max_left ..)) hu,
    t, fun i => le_mul_of_one_le_right (z.pos i).le h, ?_, fun A ha => ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
      (le_mul_of_one_le_left (by positivity) (z.one_le 0))
  · have := z.pos N
    have ht : P t ≤ K * D^N * (z N * (1+U))^N := by
      rw [mul_assoc, ← mul_pow, mul_left_comm D]
      exact H t
    linear_combination L*(D*A)*ht + L*(z N * (1+U))^N*A*(le_max_right c (K*D^N*D))

/-!
## Pure differences by shears

To prove smoothness of a nonlinear field operator it suffices to control its pure
finite differences. Express these as values on a doubled fiber: move along a chord
in field space, pulling the chord into the nonlinearity (`Lift`). One more
differencing on the chord means precomposing with a small shear of the fiber,
then subtracting. Thus if we are differencing at step size t, we gain a factor
of t in jet bounds per step (losing one derivative); see `debit`, `slide` and
`chord_bound`. Plug a tame value estimate into this argument to get what we need
for `FiniteDifference`. See `Variations.smooth`.

-/

namespace Variations

open ContinuousMultilinearMap

private theorem turn_vectors {m : ℕ} {B t : ℝ}
    (A : E [×k]→L[ℝ] F) (hA : ‖A‖ ≤ B) (x y : E)
    (hk : k ≤ m) (hy : ‖y‖ ≤ 1) (hx : ‖x-y‖ ≤ t) (ht : t ≤ 1) :
    ‖A (fun _ => x) - A (fun _ => y)‖ ≤ B * m * 2^m * t := by
  let v : Fin k → E := fun _ => x
  let w : Fin k → E := fun _ => y
  have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun _ => hy)
  have hd : ‖v-w‖ ≤ t :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hx)).mpr (fun _ => hx)
  have hv : ‖v‖ ≤ 2 := by linear_combination norm_le_insert' v w + hw + hd + ht
  refine (norm_image_sub_le A v w).trans ?_
  rw [Fintype.card_fin]
  have hB := (norm_nonneg _).trans hA
  refine mul_le_mul (mul_le_mul (mul_le_mul hA (by exact_mod_cast hk) (by positivity) hB)
    ?_ (by positivity) (by positivity)) hd (norm_nonneg _) (by positivity)
  exact (pow_le_pow_left₀ (by positivity) (max_le hv (hw.trans one_le_two)) _).trans
    (pow_le_pow_right₀ one_le_two (by omega))

-- One difference spends one derivative. Allow overestimates in the cost via a
-- master order m and radius S, to make iteration easy.

def toll (m : ℕ) : ℝ := m * 2^m + 1

private theorem debit (h : FiberBd (k+1) f (2*R) L)
    (P : E →L[ℝ] E) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hP : ∀ y, ‖P y - y‖ ≤ t * ‖y‖)
    {m : ℕ} (hm : k ≤ m) {S : ℝ} (hS : 1 ≤ S) (hR : R ≤ S) :
    FiberBd k (fun z => f (z.1, P z.2) - f z) R (toll m * S * L * t) := by
  let M := (ContinuousLinearMap.id ℝ (X d)).prodMap P
  have dM : ‖M - .id ℝ _‖ ≤ t := by
    refine ContinuousLinearMap.opNorm_le_bound _ ht (fun z =>
      max_le ?_ ((hP z.2).trans (mul_le_mul_of_nonneg_left (le_max_right ..) ht)))
    change ‖z.1 - z.1‖ ≤ _
    simpa using mul_nonneg ht (norm_nonneg z)
  have hc := h.reg.comp M.contDiff
  refine ⟨fun y => (h.per (P y)).sub (h.per y), (hc.sub h.reg).of_le (by simp), fun j hj => ?_⟩
  rintro ⟨x, y⟩ hy
  have h0 := (norm_nonneg y).trans hy
  have hL := h.nn (by positivity)
  have δ := hP y
  have hy' : ‖P y‖ ≤ 2 * R := by
    linear_combination norm_le_insert' (P y) y + δ + ‖y‖*ht1 + 2*hy
  have hj' : j < k+1 := Nat.lt_succ_of_le hj
  change ‖iteratedFDeriv ℝ j ((f ∘ M) - f) _‖ ≤ _
  have hc' := (h.lower hj'.le).reg
  rw [iteratedFDeriv_sub_apply (hc'.comp M.contDiff).contDiffAt hc'.contDiffAt,
    M.iteratedFDeriv_comp_right hc' _ le_rfl]
  -- Translation error: Lipschitz bound on the j-jet.
  have slip := (h.lip_jet hj' x hy' (hy.trans (le_mul_of_one_le_left h0 one_le_two))).trans
    (mul_le_mul_of_nonneg_left
      (δ.trans (mul_le_mul_of_nonneg_left (hy.trans hR) ht)) hL)
  -- The jet also turns from slotwise precomposition by M. Use that
  -- precomposition is itself multilinear in the linear maps.
  let A := iteratedFDeriv ℝ j f (M (x, y))
  have hb : ‖A‖ ≤ S * L :=
    (h.bound _ hj'.le _ hy').trans (le_mul_of_one_le_left hL hS)
  have hit := turn_vectors (compContinuousLinearMapLRight (E := fun _ => X d × E) A)
    ((norm_compContinuousLinearMapLRight_le _ A).trans hb)
    M (.id ℝ _) (hj.trans hm) ContinuousLinearMap.norm_id_le dM ht1
  change ‖A.compContinuousLinearMap (fun _ => M) - A‖ ≤ _ at hit
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hit slip).trans (le_of_eq ?_))
  unfold toll
  ring

open FiniteDifference

/-- The same chord will be read in field space, as a finite difference. -/
def chord (f : X d × E → F) (a : ℝ) (z : X d × E × E) :=
  f (z.1, z.2.1 + a • z.2.2)

private def shear (t : ℝ) : (E × E) →L[ℝ] E × E :=
  ((ContinuousLinearMap.fst ℝ E E) + t • ContinuousLinearMap.snd ℝ E E).prod
    (ContinuousLinearMap.snd ℝ E E)

private theorem shear_sub {t : ℝ} (ht : 0 ≤ t) (z : E × E) :
    ‖shear t z - z‖ ≤ t * ‖z‖ := by
  simpa [shear, Prod.norm_def, norm_smul, abs_of_nonneg ht,
    mul_nonneg ht (norm_nonneg z.2)] using mul_le_mul_of_nonneg_left (norm_snd_le z) ht

private def diff (f : X d × E → F) (t : ℝ) : ℕ → ℝ → X d × E × E → F
  | 0, a => chord f a
  | j+1, a => diff f t j (a+t) - diff f t j a

omit [NormedSpace ℝ F] in
private theorem slide (f : X d × E → F) (t : ℝ) (j : ℕ) (a : ℝ) (z : X d × E × E) :
    diff f t j (a+t) z = diff f t j a (z.1, shear t z.2) := by
  induction j generalizing a with
  | zero =>
    rw [add_comm]
    simp [diff, chord, shear, add_smul, add_assoc]
  | succ j ih => rw [diff, diff, Pi.sub_apply, Pi.sub_apply, ih (a+t), ih a]

private theorem chord_bound {m : ℕ} {S t : ℝ} (hf : FiberBd m f S L) (hS : 1 ≤ S)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) {n : ℕ} (hn : n+j ≤ m)
    (hR : 0 ≤ R) (hs : 2^j * R ≤ S) :
    FiberBd n (diff f t j 0) R ((toll m * S)^j * L * t^j) := by
  induction j generalizing n R with
  | zero =>
    have h := ((hf.lower (by simpa using hn : n ≤ m)).small (by simpa using hs : R ≤ S)).pre
      (ContinuousLinearMap.fst ℝ E E) (fun _ => le_max_left ..)
    unfold diff chord
    simpa using h
  | succ j ih =>
    have hRS : R ≤ S :=
      (le_mul_of_one_le_left hR (one_le_pow₀ one_le_two)).trans hs
    have h := ih (n := n+1) (R := 2*R) (by omega) (by positivity)
      (by rwa [← mul_assoc, ← pow_succ])
    rw [diff, funext (slide f t _ 0)]
    exact (debit (m := m) h (shear t) ht ht1 (shear_sub ht) (by omega) hS hRS).mono
      (le_of_eq (by ring))

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {T : H → G} {pair : (X d × E × E → F) → H → H → G}

def Good (m : ℕ) (f : X d × E → F) : Prop :=
  (∀ y, Per fun x => f (x, y)) ∧ ContDiff ℝ m f

theorem Good.chord (hf : Good k f) (a : ℝ) : Good k (chord f a) :=
  ⟨fun u => hf.1 (u.1 + a • u.2), hf.2.comp (contDiff_fst.prodMk
    (contDiff_snd.fst.add (contDiff_const.smul contDiff_snd.snd)))⟩

theorem Good.sub (hf : Good k f) {f' : X d × E → F} (hg : Good k f') :
    Good k (f - f') :=
  ⟨fun u => (hf.1 u).sub (hg.1 u), hf.2.sub hg.2⟩

/-- Line compatibility of a field operator `T` with the operator on doubled fibers. -/
structure Lift (n : ℕ) (f : X d × E → F) (T : H → G)
    (pair : (X d × E × E → F) → H → H → G) : Prop where
  along (a y v) : pair (chord f a) y v = T (y + a • v)
  sub ⦃g g'⦄ : Good n g → Good n g' →
    ∀ y v, pair (g-g') y v = pair g y v - pair g' y v

omit [NormedSpace ℝ G] in
private theorem transfer {n : ℕ} (hf : Good n f) (h : Lift n f T pair)
    (y v : H) (t : ℝ) (j : ℕ) (a : ℝ) :
    Good n (diff f t j a) ∧
    pair (diff f t j a) y v = delta (List.replicate j (t • v)) T (y + a • v) := by
  induction j generalizing a with
  | zero =>
    rw [diff]
    exact ⟨hf.chord a, h.along ..⟩
  | succ j ih =>
    obtain ⟨gl, el⟩ := ih (a+t)
    obtain ⟨gr, er⟩ := ih a
    rw [diff, h.sub gl gr, el, er, add_smul, ← add_assoc]
    exact ⟨gl.sub gr, by rw [List.replicate_succ, delta_cons]⟩

variable {m n : ℕ}

omit [NormedSpace ℝ G] in
private theorem pure {B S : ℝ} {u : H}
    (hn : n+k ≤ m) (hR : 1 ≤ R) (hf : FiberBd m f (2^k * R) L) (h : Lift n f T pair)
    (hc : toll m * (2^k * R) ≤ S)
    (hp : ∀ ⦃g A⦄, FiberBd n g R A →
      ∀ y, dist y u < 1 → ∀ v, ‖v‖ ≤ 1 → ‖pair g y v‖ ≤ B*A) :
    Pure k T u (B * (S^k * L)) 1 := by
  intro j hj y hy t ht ht1 w hw
  let v := t⁻¹ • w
  have hv : ‖v‖ ≤ 1 := by
    rwa [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ ht, mul_one]
  have hSR := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two (n := k)) hR
  have hb := chord_bound hf hSR ht.le ht1.le j (n := n) (by omega) (zero_le_one.trans hR)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (by positivity))
  have e := (transfer ⟨hf.per, (hf.lower (by omega)).reg⟩ h y v t j 0).2
  rw [zero_smul, add_zero, show t • v = w from smul_inv_smul₀ ht.ne' w] at e
  rw [← e, mul_assoc]
  refine hp (hb.mono ?_) y hy v hv
  have hL := hf.nn (by positivity)
  have h1 := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ toll m from le_add_of_nonneg_left (by positivity)) hSR
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ h1 hj).trans
      (pow_le_pow_left₀ (zero_le_one.trans h1) hc k)) hL) (by positivity)

/-- Constant for the variations argument. -/
def priceK (m k N : ℕ) (C D : ℝ) : ℝ :=
  let r := (2:ℝ)^(k+1) * C * D
  max 1 (max r
    (C * (1+D)^N * 3 * (toll m * r)^(k+1) * (2 * ((k+1:ℕ)+1 : ℝ))^(k+1)))

theorem price_one (m k N : ℕ) (C D : ℝ) : 1 ≤ priceK m k N C D := le_max_left ..

private theorem collect {C D X v L r p K : ℝ} {k n : ℕ}
    (hK : C * D^n * 3 * r^k * p ≤ K) (hX : 0 ≤ X) (hv : 0 ≤ v) (hL : 0 ≤ L) :
    C*((D*X)^n)*(3*v) * ((r*X)^k * L) * p ≤ K*L*X^(n+k)*v := by
  linear_combination L*X^(n+k)*v*hK

/-- Tame value estimate on the doubled fiber implies smoothness on the original,
with polynomial growth in: a low cost `U`; an optional external cost `Z`.
Heuristic for application: increase the low cost to `D*(1+U)` so as to cover a
unit ball of base points and include the variations; verify lift compatibility;
then apply your value estimate at the enlarged low cost. -/
theorem smooth [CompleteSpace G] (u : H) (hn : n+(k+1) ≤ m)
    {N : ℕ} {C D Z U : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hU : 0 ≤ U)
    (hf : FiberBd m f (priceK m k N C D * (1+U)) L) (h : Lift n f T pair)
    (hp : let V := D*(1+U)
          ∀ ⦃g A⦄, FiberBd n g (C*V) A →
            ∀ y, dist y u < 1 → ∀ v, ‖v‖ ≤ 1 →
              ‖pair g y v‖ ≤ C * A * (Z*(1+V))^N * (1+(‖y‖+1))) :
    ContDiffAt ℝ k T u ∧
      ‖iteratedFDeriv ℝ k T u‖ ≤ priceK m k N C D * L * (Z*(1+U))^(N+(k+1)) * (1+‖u‖) := by
  let r := (2:ℝ)^(k+1) * C * D
  let X := Z*(1+U)
  let R := C*(D*(1+U))
  let B := C * ((1+D)*X)^N * (3*(1+‖u‖))
  have hu : 1 ≤ 1+U := le_add_of_nonneg_right hU
  have hX : 1+U ≤ X := le_mul_of_one_le_left (zero_le_one.trans hu) hZ
  have X0 : 0 ≤ X := (zero_le_one.trans hu).trans hX
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC
    (one_le_mul_of_one_le_of_one_le hD hu)
  have hB : 0 ≤ B := by unfold B X; positivity
  -- The enlarged radius fits; so we can invoke the shear bound.
  have hr : r ≤ priceK m k N C D := le_max_of_le_right (le_max_left ..)
  have eR : 2^(k+1) * R = r * (1+U) := by simp only [r, R, mul_assoc]
  have hf' : FiberBd m f (2^(k+1) * R) L :=
    hf.small (eR.le.trans (mul_le_mul_of_nonneg_right hr (zero_le_one.trans hu)))
  -- Read off the value estimate on the doubled fiber.
  have test (g) (A) (hg : FiberBd n g R A) (y) (hy : dist y u < 1) (v) (hv : ‖v‖ ≤ 1) :
      ‖pair g y v‖ ≤ B*A := by
    refine (hp hg y hy v hv).trans ?_
    unfold B X
    rw [mul_left_comm (1+D) Z, mul_right_comm (_ * _ ^ _) _ A, mul_right_comm C _ A]
    rw [mul_assoc (C*A), mul_assoc (C*A)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (hg.nn (zero_le_one.trans hR)))
    refine mul_le_mul_of_nonneg ?_ ?_ (by positivity) (by positivity)
    · exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by linear_combination hU) (by positivity)) _
    · rw [dist_eq_norm] at hy
      linear_combination norm_sub_norm_le y u + hy.le + 2*norm_nonneg u
  -- Apply pure differences with cost per step toll * r * X; collect.
  have hL := hf'.nn (mul_nonneg (by positivity) (zero_le_one.trans hR))
  have ht : 0 ≤ toll m * r := by unfold toll r; positivity
  have hc : toll m * (2^(k+1) * R) ≤ toll m * r * X := by
    rw [eR, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hX ht
  obtain ⟨reg, hl⟩ := ((pure hn hR hf' h hc test).mixed
    (mul_nonneg hB (mul_nonneg (pow_nonneg (mul_nonneg ht X0) _) hL))).regular zero_lt_one
  refine ⟨reg, hl.trans ?_⟩
  exact collect (le_max_of_le_right (le_max_right ..)) X0 (by positivity) hL

end Variations
end Stair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
