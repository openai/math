module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.RigMPotentialDesignAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Oscillatory integrals with subtraction

A moment criterion and parameter convergence for smooth Fourier integrals
that would have an infrared divergence if the constant term weren't
subtracted. Used both for linear waves (where no subtraction is needed)
and for the impulse potential (where subtraction is essential).
Also proves `WaveTheory` and `WaveDesign`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

def cis (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_add (x y) : cis (x + y) = cis x * cis y := by
  simp [cis, mul_add, Complex.exp_add]

lemma norm_cis (x) : ‖cis x‖ = 1 := by rw [cis, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma continuous_cis : Continuous cis := by unfold cis; fun_prop

lemma norm_cis_sub_one_le (x) : ‖cis x - 1‖ ≤ 2 * ‖x‖ := by
  rcases le_total ‖x‖ 1 with h | h
  · simpa [cis] using Complex.norm_exp_sub_one_le (x := Complex.I * x) (by simpa using h)
  · apply (norm_sub_le ..).trans
    rw [norm_cis, norm_one]
    linarith

variable {X E : Type*} [MeasureSpace X] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {d : ℕ}

def symbol (l : List (Fin d)) (k : V d) : ℂ :=
  (l.map fun i => Complex.I * k i).prod

lemma continuous_symbol (l : List (Fin d)) : Continuous (symbol l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih => exact (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul ih

lemma norm_symbol_le (l : List (Fin d)) (k : V d) : ‖symbol l k‖ ≤ ‖k‖ ^ l.length := by
  induction l with
  | nil => simp [symbol]
  | cons i l ih =>
    change ‖(Complex.I * ↑(k i)) * symbol l k‖ ≤ ‖k‖ ^ (l.length + 1)
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, one_mul, pow_succ']
    gcongr
    exact norm_le_pi_norm k i

/-- `c = 1` subtracts the origin; `c = 0` doesn't. -/
def osc (c : ℂ) (k : X → V d) (a : X → E) (z : V d) : E :=
  ∫ x, (cis (k x ⬝ᵥ z) - c) • a x

structure Moments (c : ℂ) (k : X → V d) (a : X → E) : Prop where
  freq : AEStronglyMeasurable k
  amp : AEStronglyMeasurable a
  moment : ∀ n : ℕ, (c ≠ 1 ∨ n ≠ 0) → Integrable (fun x => ‖k x‖ ^ n * ‖a x‖)

variable {c : ℂ} {k : X → V d} {a : X → E}

namespace Moments

omit [NormedSpace ℂ E] in
lemma integrable_amp (h : Moments c k a) (hc : c ≠ 1) : Integrable a :=
  (integrable_norm_iff h.amp).mp (by simpa using h.moment 0 (.inl hc))

private lemma bound (k z : V d) (a : E) {r} (hz : ‖z‖ ≤ r) :
    ‖(cis (k ⬝ᵥ z) - 1) • a‖ ≤ 2 * d * r * (‖k‖ ^ 1 * ‖a‖) := by
  rw [norm_smul]
  apply (mul_le_mul_of_nonneg_right (norm_cis_sub_one_le _) (norm_nonneg a)).trans
  calc
    _ ≤ 2 * (d * ‖k‖ * ‖z‖) * ‖a‖ := by gcongr; exact norm_dotProduct_le k z
    _ ≤ 2 * (d * ‖k‖ * r) * ‖a‖ := by gcongr
    _ = _ := by ring

private lemma bound' (c) (k z : V d) (a : E) :
    ‖(cis (k ⬝ᵥ z) - c) • a‖ ≤ (1 + ‖c‖) * (‖k‖ ^ 0 * ‖a‖) := by
  rw [norm_smul, pow_zero, one_mul]
  gcongr
  exact (norm_sub_le ..).trans (by rw [norm_cis])

lemma integrable (h : Moments c k a) (z : V d) :
    Integrable (fun x => (cis (k x ⬝ᵥ z) - c) • a x) := by
  have hc : Continuous (fun k : V d => cis (k ⬝ᵥ z) - c) :=
    (continuous_cis.comp (continuous_id.dotProduct continuous_const)).sub continuous_const
  have hm := (hc.comp_aestronglyMeasurable h.freq).smul h.amp
  rcases eq_or_ne c 1 with rfl | h1
  · exact ((h.moment 1 (.inr one_ne_zero)).const_mul _).mono' hm
      (.of_forall fun _ => bound _ _ _ le_rfl)
  · exact ((h.moment 0 (.inl h1)).const_mul _).mono' hm
      (.of_forall fun _ => bound' ..)

def phase (k : V d) : V d →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun z := Complex.I * (k ⬝ᵥ z : ℝ)
    map_add' := by simp [dotProduct_add, mul_add]
    map_smul' := by simp [dotProduct_smul, mul_left_comm]
  }

lemma norm_phase_le (k v : V d) : ‖phase k v‖ ≤ d * ‖k‖ * ‖v‖ := by
  change ‖Complex.I * (k ⬝ᵥ v : ℝ)‖ ≤ _
  simpa using norm_dotProduct_le k v

lemma continuous_phase (v : V d) : Continuous (fun k => phase k v) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.dotProduct continuous_const))

lemma mark (h : Moments c k a) (v : V d) :
    Moments 0 k (fun x => phase (k x) v • a x) := by
  have hm := ((continuous_phase v).comp_aestronglyMeasurable h.freq).smul h.amp
  refine ⟨h.freq, hm, fun n _ =>
    ((h.moment (n + 1) (.inr n.succ_ne_zero)).const_mul (d * ‖v‖)).mono'
      (((continuous_id.pow n).comp_aestronglyMeasurable h.freq.norm).mul hm.norm) (.of_forall fun x => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), norm_smul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (norm_phase_le ..) (norm_nonneg _)) (by positivity))
  exact le_of_eq (by ring)

lemma diff_osc (h : Moments c k a) (z : V d) :
    DifferentiableAt ℝ (osc c k a) z ∧ ∀ v, fderiv ℝ (osc c k a) z v =
      osc 0 k (fun x => phase (k x) v • a x) z := by
  let A (z k : V d) (b : E) := (cis (k ⬝ᵥ z) • phase k).smulRight b
  have hc : Continuous (fun p : V d × E => A z p.1 p.2) := by
    rw [← contDiff_zero (𝕜 := ℝ), contDiff_clm_apply_iff]
    intro v
    rw [contDiff_zero]
    simp only [A, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    exact ((continuous_cis.comp (continuous_fst.dotProduct continuous_const)).mul
      ((continuous_phase v).comp continuous_fst)).smul continuous_snd
  let F z x := A z (k x) (a x)
  have hm : AEStronglyMeasurable (F z) :=
    hc.comp_aestronglyMeasurable (f := fun x => (k x, a x)) (h.freq.prodMk h.amp)
  have hi := (h.moment 1 (.inr one_ne_zero)).const_mul (d : ℝ)
  have bd (z x) : ‖F z x‖ ≤ d * (‖k x‖ ^ 1 * ‖a x‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    simp only [F, A, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      norm_smul, norm_mul, norm_cis, one_mul]
    exact (mul_le_mul_of_nonneg_right (norm_phase_le ..) (norm_nonneg _)).trans
      (le_of_eq (by ring))
  have D : HasFDerivAt (osc c k a) (∫ x, F z x) z :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem
      (.of_forall fun y => (h.integrable y).1) (h.integrable z) hm
      (.of_forall fun x y _ => bd y x) hi (.of_forall fun x _ _ =>
        (((phase (k x)).hasFDerivAt.cexp).sub_const c).smul_const (a x))
  refine ⟨D.differentiableAt, fun v => ?_⟩
  rw [D.fderiv, ContinuousLinearMap.integral_apply
    (hi.mono' hm (.of_forall <| bd z)), osc]
  simp only [F, A, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul, sub_zero, mul_smul]

lemma cd (h : Moments c k a) : ContDiff ℝ ∞ (osc c k a) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing c a with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    exact fun z => (h.diff_osc z).1.continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun z => (h.diff_osc z).1, by simp, fun v => ?_⟩
    simp_rw [fun z => (h.diff_osc z).2 v]
    exact ih (h.mark v)

lemma pds_osc (h : Moments c k a) (l : List (Fin d)) (z) :
    pds l (osc c k a) z =
      ∫ x, ((cis (k x ⬝ᵥ z) - if l = [] then c else 0) * symbol l (k x)) • a x := by
  induction l using List.reverseRecOn generalizing c a with
  | nil =>
    simp only [symbol, List.map_nil, List.prod_nil, ite_true, mul_one]; rfl
  | append_singleton l i ih =>
    let v : V d := Pi.single i 1
    have e : pds [i] (osc c k a) = _ := funext fun z => (h.diff_osc z).2 v
    rw [pds_append, e, ih (h.mark v)]
    have e' (k) : phase k v = Complex.I * k i := by
      change Complex.I * ↑(k ⬝ᵥ Pi.single i 1) = _
      rw [dotProduct_single, mul_one]
    simp [symbol, e', ← mul_smul, mul_assoc]

end Moments

variable {I : Type*} {l : Filter I}

/-- A criterion for smooth convergence via partials. -/
lemma tends_of_pds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : I → V d → F} {g : V d → F} {z : V d}
    (hf : ∀ᶠ i in l, ContDiff ℝ ∞ (f i)) (hg : ContDiff ℝ ∞ g)
    (ht : ∀ L, Tendsto (fun p => pds L (f p.1) p.2) (l ×ˢ 𝓝 z) (𝓝 (pds L g z))) :
    TendsCAt ∞ l f g z := by
  refine ⟨hg.contDiffAt, fun hk _ => (tendsto_fst.eventually hf).mono fun _ h =>
    h.contDiffAt.of_le hk, fun k hk => ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cmm_le_sum _)
  rw [show (0 : ℝ) = ∑ _ : Fin k → Fin d, 0 from (Finset.sum_const_zero).symm]
  apply tendsto_finsetSum
  intro i _
  simp only [sub_apply, ← pds_ofFn (hg.contDiffAt.of_le hk)]
  rw [← tendsto_iff_norm_sub_tendsto_zero]
  exact (ht (List.ofFn i)).congr' ((tendsto_fst.eventually hf).mono fun _ h =>
    pds_ofFn (h.contDiffAt.of_le hk) i)

/-- Integrand for iterated partials. -/
def term (c : ℂ) (L : List (Fin d)) (z k : V d) (a : E) : E :=
  ((cis (k ⬝ᵥ z) - if L = [] then c else 0) * symbol L k) • a

lemma continuous_term (c) (L : List (Fin d)) :
    Continuous (fun p : V d × V d × E => term c L p.1 p.2.1 p.2.2) :=
  (((continuous_cis.comp (continuous_snd.fst.dotProduct continuous_fst)).sub continuous_const).mul
    ((continuous_symbol L).comp continuous_snd.fst)).smul continuous_snd.snd

lemma Moments.aesm_term (h : Moments c k a) (L : List (Fin d)) (z) :
    AEStronglyMeasurable (fun x => term c L z (k x) (a x)) :=
  (continuous_term c L).comp_aestronglyMeasurable (f := fun x => (z, k x, a x))
    (aestronglyMeasurable_const.prodMk (h.freq.prodMk h.amp))

lemma bound_term_pos {L : List (Fin d)} (hL : L ≠ []) (c z k) (a : E) :
    ‖term c L z k a‖ ≤ ‖k‖ ^ L.length * ‖a‖ := by
  rw [term, ite_eq_right hL, sub_zero, norm_smul, norm_mul, norm_cis, one_mul]
  exact mul_le_mul_of_nonneg_right (norm_symbol_le ..) (norm_nonneg _)

private lemma bound_term (c) (L : List (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ n : ℕ, (c ≠ 1 ∨ n ≠ 0) ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ z, ‖z‖ ≤ r → ∀ k (a : E),
      ‖term c L z k a‖ ≤ A * (‖k‖ ^ n * ‖a‖) := by
  rcases eq_or_ne L [] with rfl | hL
  · simp only [term, symbol, List.map_nil, List.prod_nil, ite_true, mul_one]
    rcases eq_or_ne c 1 with rfl | hc
    · exact ⟨1, .inr one_ne_zero, 2 * d * r, by positivity, fun _ hz _ _ => Moments.bound _ _ _ hz⟩
    · exact ⟨0, .inl hc, 1 + ‖c‖, by positivity, fun _ _ _ _ => Moments.bound' ..⟩
  · exact ⟨L.length, .inr (by simpa), 1, zero_le_one, fun _ _ _ _ => by
      rw [one_mul]; exact bound_term_pos hL ..⟩

lemma Moments.integrable_term (h : Moments c k a) (L) (z) :
    Integrable (fun x => term c L z (k x) (a x)) := by
  obtain ⟨n, hn, A, -, b⟩ := bound_term (E := E) c L (norm_nonneg z)
  exact ((h.moment n hn).const_mul A).mono' (h.aesm_term L z)
    (.of_forall fun _ => b z le_rfl ..)

structure Limit (l : Filter I) (c : ℂ) (k : X → V d) (a : X → E)
    (K : I → X → V d) (A : I → X → E) : Prop where
  base : Moments c k a
  eventually_moments : ∀ᶠ i in l, Moments c (K i) (A i)
  bound : ∀ n : ℕ, (c ≠ 1 ∨ n ≠ 0) → ∃ B : X → ℝ, Integrable B ∧
    ∀ᶠ i in l, ∀ᵐ x, ‖K i x‖ ^ n * ‖A i x‖ ≤ B x
  tends : ∀ᵐ x, Tendsto (fun i => (K i x, A i x)) l (𝓝 (k x, a x))

lemma Limit.tends_osc [l.IsCountablyGenerated] {K A} (h : Limit l c k a K A) (z) :
    TendsCAt ∞ l (fun i => osc c (K i) (A i)) (osc c k a) z := by
  apply tends_of_pds (h.eventually_moments.mono fun _ h => h.cd) h.base.cd
  intro L
  have he : ∀ᶠ p in l ×ˢ 𝓝 z, Moments c (K p.1) (A p.1) :=
    tendsto_fst.eventually h.eventually_moments
  rw [h.base.pds_osc]
  suffices Tendsto (fun p => ∫ x, term c L p.2 (K p.1 x) (A p.1 x)) (l ×ˢ 𝓝 z)
      (𝓝 (∫ x, term c L z (k x) (a x))) from
    this.congr' (he.mono fun _ h => (h.pds_osc ..).symm)
  obtain ⟨n, hn, M, hm, b⟩ := bound_term (E := E) c L (show 0 ≤ ‖z‖ + 1 by positivity)
  obtain ⟨B, hi, hb⟩ := h.bound n hn
  refine tendsto_integral_filter_of_dominated_convergence _
    (he.mono fun _ h => h.aesm_term _ _) ?_ (hi.const_mul M) ?_
  · filter_upwards [tendsto_fst.eventually hb,
      tendsto_snd.norm.eventually (ge_mem_nhds (lt_add_one _))] with p h hz
    exact h.mono fun _ h => (b p.2 hz _ _).trans (mul_le_mul_of_nonneg_left h hm)
  · exact h.tends.mono fun x h => ((continuous_term c L).tendsto (z, k x, a x)).comp
      (f := fun p : I × V d => (p.2, K p.1 x, A p.1 x))
      (tendsto_snd.prodMk_nhds (h.comp tendsto_fst))

/-! ## The linear pulse -/

variable {p : Profile} [TopologicalSpace I] {P : I → Profile} {s : Set I} {i : I}

lemma family_bound (hp : Family P s) (hi : i ∈ s) :
    ∃ B > 0, ∀ᶠ j in 𝓝[s] i, Band (P j) B ∧ ∀ ξ, ‖P j ξ‖ ≤ B := by
  obtain ⟨A, ha, h⟩ := hp.band
  obtain ⟨M, hm⟩ := (isCompact_rad_le A).exists_uniform_le (l := 𝓝[s] i)
    (f := fun z => ‖P z.1 z.2‖) fun ξ _ => ⟨_, (hp.tends i hi ξ).tendsto.norm.eventually
      (ge_mem_nhds (lt_add_one _))⟩
  have pos := ha.trans_le (le_max_left A M)
  refine ⟨max A M, pos, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hm.all_of_nhdsSet] with j hj hm
  refine ⟨(h j hj).mono ha (le_max_left ..), fun ξ => ?_⟩
  rcases eq_or_ne (P j ξ) 0 with he | hn
  · rw [he, norm_zero]; exact pos.le
  · exact (hm ξ (h j hj ξ hn).2).trans (le_max_right ..)

def amp (p : Profile) (ξ : V 3) : Ten ℂ := (rad ξ : ℂ)⁻¹ • p ξ

def both : Ten ℂ →L[ℝ] Ten ℝ :=
  (2 : ℝ) • LinearMap.toContinuousLinearMap {
    toFun := re
    map_add' := re_add
    map_smul' := re_smul
  }

lemma wave_eq (p : Profile) : wave p = fun z => both (osc 0 freq (amp p) z) := by
  funext z
  simp only [wave, osc, amp, cis, sub_zero, div_eq_mul_inv, mul_smul]
  rfl

lemma moments_wave (hp : Good p) : Moments 0 freq (amp p) := by
  have hc : Continuous (amp p) := hp.continuous_weight fun ξ hξ =>
    continuous_rad.continuousAt.ofReal.inv₀ (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hξ))
  have hs : HasCompactSupport (amp p) := hp.compactSupport.smul_left (f := fun ξ => (rad ξ : ℂ)⁻¹)
  exact ⟨continuous_freq.aestronglyMeasurable, hc.aestronglyMeasurable, fun n _ =>
    ((continuous_freq.norm.pow n).mul hc.norm).integrable_of_hasCompactSupport hs.norm.mul_left⟩

lemma limit_wave (hp : Family P s) (hi : i ∈ s) :
    Limit (𝓝[s] i) 0 freq (amp (P i)) (fun _ => freq) (fun j => amp (P j)) where
  base := moments_wave (hp.good i hi)
  eventually_moments := (eventually_mem_nhdsWithin).mono fun j hj => moments_wave (hp.good j hj)
  tends := .of_forall fun ξ => tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.smul ((hp.tends i hi ξ).tendsto_apply tendsto_const_nhds))
  bound n _ := by
    obtain ⟨B, hb, h⟩ := family_bound hp hi
    have hc := isCompact_rad_le (n := 3) B
    refine ⟨{ξ | rad ξ ≤ B}.indicator (fun ξ => ‖freq ξ‖ ^ n * (B * B)), ?_, ?_⟩
    · rw [integrable_indicator_iff hc.measurableSet]
      exact ((continuous_freq.norm.pow n).mul continuous_const).continuousOn.integrableOn_compact hc
    · filter_upwards [h] with j hj
      apply Eventually.of_forall
      intro ξ
      rw [amp, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (rad_nonneg ξ)]
      rcases eq_or_ne (P j ξ) 0 with he | hn
      · rw [he, norm_zero, mul_zero, mul_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · obtain ⟨h1, h2⟩ := hj.1 ξ hn
        rw [indicator_of_mem (show ξ ∈ {ξ | rad ξ ≤ B} from h2)]
        have : (rad ξ)⁻¹ ≤ B := by simpa using one_div_le_one_div_of_le (by positivity) h1
        gcongr
        exact hj.2 ξ

theorem waveTheory : WaveTheory where
  cd_wave hp := by
    rw [wave_eq]
    exact both.contDiff.comp (moments_wave hp).cd
  pds_wave hp l z := by
    have h := moments_wave hp
    rw [wave_eq, pds_clm_comp (l := l) both (contDiff_infty.mp h.cd _).contDiffAt, h.pds_osc]
    simp only [ite_self, sub_zero, symbol, amp, cis, div_eq_mul_inv, mul_smul]
    conv_rhs => enter [2, 1, 2, ξ]; rw [smul_comm]
    rfl
  tends_wave hp _ hi z := by
    simp only [wave_eq]
    exact ((limit_wave hp hi).tends_osc z).clm both

/-! ## Linear wave jet design

Jets realized with a direction constraint form a subspace, hence closed.
By concentrating spectrally we get jets from single frequencies. Then
vary the frequency magnitude to isolate each homogeneous degree.
-/

namespace Tiny

attribute [local instance] waveTheory

open Pulse

def lift (h : Ten ℝ) : Ten ℂ := fun j => h j

def base (h : Ten ℝ) (a : ℂ) : Profile := fun ξ => a • lift (tt (dir ξ) *ᵥ h)

lemma re_lift (a : ℂ) (h : Ten ℝ) : re (a • lift h) = a.re • h := by
  funext j; simp [lift, re]

lemma im_lift (a : ℂ) (h : Ten ℝ) : im (a • lift h) = a.im • h := by
  funext j; simp [lift, im]

lemma cd_base (h a) {ξ} (hx : ξ ≠ 0) : ContDiffAt ℝ ∞ (base h a) ξ := by
  have hw : ContDiffAt ℝ ∞ (fun ξ => tt (dir ξ)) ξ :=
    contDiffWithinAt_univ.mp (smooth_tt ((contDiffAt_dir hx).contDiffWithinAt))
  have ht : ContDiffAt ℝ ∞ (fun ξ => tt (dir ξ) *ᵥ h) ξ := hw.matrix_mulVec contDiffAt_const
  refine contDiffAt_const.fun_smul (contDiffAt_pi.mpr fun j => ?_)
  exact Complex.ofRealCLM.contDiff.comp_contDiffAt _ (contDiffAt_pi.mp ht j)

def moll (x : V 3) (n : ℕ) : ContDiffBump x :=
  ⟨(1 / (n + 1 : ℝ)) / 2, 1 / (n + 1 : ℝ), by positivity, half_lt_self (by positivity)⟩

def blob (x : V 3) (n : ℕ) := (moll x n).normed volume

lemma shrinks (x) (s : Set (V 3)) (hs : s ∈ 𝓝 x) :
    ∀ᶠ n in atTop, Function.support (blob x n) ⊆ s :=
  tendsto_smallSets_iff.mp (ContDiffBump.tendsto_support_normed_smallSets
    (φ := moll x) tendsto_one_div_add_atTop_nhds_zero_nat) s hs

def shot (h : Ten ℝ) (a : ℂ) (x : V 3) (n : ℕ) : Profile := fun ξ => blob x n ξ • base h a ξ

variable {S : Set (V 3)} {x : V 3}

lemma shot_good (h a) (hx : 0 < rad x) (hs : dir x ∈ interior S) :
    ∀ᶠ n in atTop, Good (shot h a x n) ∧ Support (shot h a x n) S := by
  obtain ⟨B, hb, hxB⟩ : ∃ B > 0, rad x ∈ Ioo B⁻¹ B := by
    obtain ⟨B, hB⟩ := exists_gt (max (rad x)⁻¹ (rad x))
    obtain ⟨hlo, hhi⟩ := max_lt_iff.mp hB
    exact ⟨B, hx.trans hhi, (inv_lt_comm₀ (hx.trans hhi) hx).mpr hlo, hhi⟩
  have hd := (contDiffAt_dir (k := ∞) (rad_eq_zero.not.mp hx.ne')).continuousAt
  have e : {ξ | rad ξ ∈ Ioo B⁻¹ B ∧ dir ξ ∈ S} ∈ 𝓝 x :=
    inter_mem (continuous_rad.continuousAt (isOpen_Ioo.mem_nhds hxB))
      (hd (mem_interior_iff_mem_nhds.mp hs))
  filter_upwards [shrinks x _ e] with n hn
  have b ξ (hξ : shot h a x n ξ ≠ 0) := hn (show ξ ∈ Function.support (blob x n) from
    fun he => hξ (by rw [shot, he, zero_smul]))
  have z : (fun _ => 0) =ᶠ[𝓝 0] shot h a x n := by
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds
      (show rad (0 : V 3) < B⁻¹ by simpa using inv_pos.mpr hb))] with ξ hξ
    exact (not_ne_iff.mp fun hh => hξ.not_gt (b ξ hh).1.1).symm
  have t ξ : TT (dir ξ) (re (shot h a x n ξ)) ∧ TT (dir ξ) (im (shot h a x n ξ)) := by
    rcases eq_or_ne ξ 0 with rfl | hne
    · rw [← z.self_of_nhds]; exact ⟨TT.zero, TT.zero⟩
    · have ht := tt_TT (w := dir ξ) (by rw [← rad_sq, rad_dir hne, one_pow]) h
      rw [shot, base, re_smul, im_smul, re_lift, im_lift]
      exact ⟨(ht.smul _).smul _, (ht.smul _).smul _⟩
  refine ⟨⟨?_, ⟨B, hb, fun ξ h => Ioo_subset_Icc_self (b ξ h).1⟩,
    fun ξ => (t ξ).1, fun ξ => (t ξ).2⟩, fun ξ h => (b ξ h).2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro ξ
  rcases eq_or_ne ξ 0 with rfl | hne
  · exact contDiffAt_const.congr_of_eventuallyEq z.symm
  · have hc : ContDiff ℝ ∞ (blob x n) := (moll x n).contDiff_normed
    exact hc.contDiffAt.fun_smul (cd_base h a hne)

lemma blob_peak {f : V 3 → Ten ℂ}
    (hc : ContinuousAt f x) (hi : ∀ᶠ n in atTop, Integrable (fun ξ => blob x n ξ • f ξ)) :
    Tendsto (fun n => ∫ ξ, blob x n ξ • f ξ) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hi, shrinks x _ (hc (Metric.ball_mem_nhds _ (half_pos he)))] with n hn h
  have bi : Integrable (blob x n) :=
    (moll x n).continuous_normed.integrable_of_hasCompactSupport (moll x n).hasCompactSupport_normed
  have e : ∫ ξ, blob x n ξ • f x = f x := (moll x n).integral_normed_smul _ _
  rw [dist_eq_norm, ← e, ← integral_sub hn (bi.smul_const _)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (bi.mul_const (ε/2)) ?_)
  · rw [integral_mul_const, blob, ContDiffBump.integral_normed, one_mul]
    exact half_lt_self he
  · apply Eventually.of_forall
    intro ξ
    have hp : 0 ≤ blob x n ξ := (moll x n).nonneg_normed _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp, ← dist_eq_norm]
    rcases eq_or_ne (blob x n ξ) 0 with r | r
    · rw [r, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (Metric.mem_ball.mp (h r)).le hp

def realized (S : Set (V 3)) (J : ℕ) :
    Submodule ℝ (Taylor.through (Fin 4) J → Ten ℝ) where
  carrier := {j | ∃ p : Profile, Good p ∧ Support p S ∧ Taylor.pack _ p.wave = j}
  zero_mem' := by
    refine ⟨0, Good.zero, Support.zero, ?_⟩
    rw [wave_zero]
    exact funext fun _ => Taylor.coeff_zero
  add_mem' := by
    rintro _ _ ⟨p, hp, sp, rfl⟩ ⟨q, hq, sq, rfl⟩
    refine ⟨p + q, hp.add hq, sp.add sq, ?_⟩
    rw [wave_add hp hq]
    exact funext fun _ => Taylor.coeff_add
      (contDiff_infty.mp hp.cd_wave _).contDiffAt (contDiff_infty.mp hq.cd_wave _).contDiffAt
  smul_mem' := by
    rintro c _ ⟨p, hp, sp, rfl⟩
    refine ⟨c • p, hp.smul c, sp.smul c, ?_⟩
    rw [wave_smul]
    exact funext fun _ => Taylor.coeff_const_smul c

lemma frequency_mem (h a) (hx : 0 < rad x) (hs : dir x ∈ interior S) (J) :
    (fun i => both ((symbol i.val.toList (freq x) / rad x) • base h a x)) ∈ realized S J := by
  have e := shot_good h a hx hs
  apply (realized S J).closed_of_finiteDimensional.mem_of_tendsto
    (f := fun n => Taylor.pack _ (shot h a x n).wave) _ (e.mono fun _ g => ⟨_, g.1, g.2, rfl⟩)
  apply tendsto_pi_nhds.mpr
  intro i
  let w (ξ : V 3) := symbol i.val.toList (freq ξ) / rad ξ
  have hw ξ (hξ : ξ ≠ 0) : ContinuousAt w ξ :=
    ((continuous_symbol _).comp continuous_freq).continuousAt.div continuous_rad.continuousAt.ofReal
      (Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hξ))
  have hn := rad_eq_zero.not.mp hx.ne'
  have swap n ξ : blob x n ξ • (w ξ • base h a ξ) = w ξ • shot h a x n ξ := smul_comm ..
  have t : Tendsto (fun n => ∫ ξ, w ξ • shot h a x n ξ) atTop (𝓝 (w x • base h a x)) := by
    simp_rw [← swap]
    apply blob_peak ((hw x hn).smul (cd_base h a hn).continuousAt)
    exact e.mono fun _ g => (g.1.integrable_weight hw).congr
      (.of_forall fun ξ => (swap _ ξ).symm)
  apply ((both.continuous.tendsto _).comp t).congr'
  filter_upwards [e] with n g
  rw [Taylor.pack, Taylor.coeff, g.1.pds_wave]
  simp only [dotProduct_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rfl

private lemma homogeneous_mem {ι F : Type*} [Finite ι] [AddCommGroup F] [Module ℝ F]
    (M : Submodule ℝ (ι → F)) (d : ι → ℕ) (k : ℕ) (v : ι → F)
    (h : ∀ t : ℝ, 0 < t → (fun i => t ^ d i • v i) ∈ M) :
    (fun i => if d i = k then v i else 0) ∈ M := by
  classical
  suffices ∀ s : Finset ℕ, ∃ u : ι → F,
      (∀ i, d i = k → u i = v i) ∧ (∀ i, d i ≠ k → d i ∈ s → u i = 0) ∧
      ∀ t : ℝ, 0 < t → (fun i => t ^ d i • u i) ∈ M by
    let ft := Fintype.ofFinite ι
    obtain ⟨u, hu, hz, hm⟩ := this (Finset.univ.image d)
    convert hm 1 one_pos using 1
    ext i
    rw [one_pow, one_smul]
    split
    · exact (hu i ‹_›).symm
    · exact (hz i ‹_› (Finset.mem_image_of_mem d (Finset.mem_univ i))).symm
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨v, by simp, by simp, h⟩
  | @insert n s _ ih =>
    obtain ⟨u, hu, hz, hm⟩ := ih
    rcases eq_or_ne k n with rfl | hne
    · exact ⟨u, hu, fun i hi h => hz i hi ((Finset.mem_insert.mp h).resolve_left hi), hm⟩
    let c := (2 ^ k - 2 ^ n : ℝ)⁻¹
    refine ⟨fun i => (c * (2 ^ d i - 2 ^ n)) • u i, ?_, ?_, ?_⟩
    · intro i hi
      have hp : (2 : ℝ) ^ k ≠ 2 ^ n := (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.ne hne
      simp [hi, c, sub_eq_zero, hp, hu i hi]
    · intro i hi hs
      rcases Finset.mem_insert.mp hs with he | hs
      · simp [he]
      · simp [hz i hi hs]
    · intro t ht
      convert M.smul_mem c (M.sub_mem (hm (2 * t) (by positivity))
        (M.smul_mem (2 ^ n) (hm t ht))) using 1
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, ← mul_smul, ← sub_smul, mul_pow]
      congr 1
      ring

lemma symbol_toList {d} (s : Multiset (Fin d)) (w : V d) :
    symbol s.toList w = Complex.I ^ s.card * Taylor.powMon s w := by
  suffices ∀ l : List (Fin d), symbol l w =
      Complex.I ^ (Multiset.card (l : Multiset (Fin d))) * Taylor.powMon l w by simpa using this s.toList
  intro l
  induction l with
  | nil => simp [symbol, Taylor.powMon_empty]
  | cons i l ih =>
    change (_ * symbol l w) = _
    rw [ih, ← Multiset.cons_coe, Taylor.powMon_cons, Complex.ofReal_mul, Multiset.card_cons]
    ring

lemma scaled_mem (J) {w : V 3} (hu : rad w = 1) (hs : w ∈ interior S)
    {h : Ten ℝ} (ht : TT w h) (a : ℂ) (t : ℝ) (hp : 0 < t) :
    (fun i => t ^ i.val.card • both ((symbol i.val.toList (tx 1 (-w)) * a) • lift h)) ∈
      realized S J := by
  have he : rad (t • w) = t := by rw [rad_smul, hu, abs_of_pos hp, mul_one]
  have hd : dir (t • w) = w := by rw [dir_smul hp]; simp [dir, hu]
  have hf : freq (t • w) = t • tx 1 (-w) := by rw [freq, he, ← tx_smul, mul_one, smul_neg]
  have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  convert frequency_mem h (t * a) (show 0 < rad (t • w) by rwa [he]) (by rwa [hd]) J using 1
  funext i
  rw [← map_smul, hf, he, base, hd, ht.tt_eq, smul_smul, symbol_toList, symbol_toList,
    Taylor.powMon_smul, Complex.ofReal_mul, ← IsScalarTower.algebraMap_smul ℂ (t ^ _), smul_smul]
  congr 2
  rw [Complex.coe_algebraMap]
  field_simp

lemma pure_mem (J k) {w : V 3} (hu : rad w = 1) (hs : w ∈ interior S)
    {h : Ten ℝ} (ht : TT w h) :
    Taylor.pack _ (fun z => (tx 1 (-w) ⬝ᵥ z) ^ k • h) ∈ realized S J := by
  let A := tx 1 (-w)
  let a := ((k.factorial : ℝ) : ℂ) / (2 * Complex.I ^ k)
  convert homogeneous_mem (realized S J) (fun i => i.val.card) k
    (fun i => both ((symbol i.val.toList A * a) • lift h)) (scaled_mem J hu hs ht a) using 1
  funext i
  have hp := Taylor.isHom_dot_pow (n := k) A
  rw [Taylor.pack, Taylor.coeff_smul_const hp.contDiffAt]
  split
  · rename_i hi
    have e : symbol i.val.toList A * a =
        (((k.factorial * Taylor.powMon i.val A) / 2 : ℝ) : ℂ) := by
      rw [symbol_toList, hi]
      dsimp [a]
      push_cast
      field_simp
    rw [Taylor.coeff_dot_pow A hi, e]
    change _ = (2 : ℝ) • re _
    rw [re_lift, Complex.ofReal_re, smul_smul]
    congr 1
    ring
  · rename_i hi
    rw [← hp.part_eq, Taylor.coeff_part, ite_eq_right (by simpa using hi), zero_smul]

end Tiny

theorem waveDesign : WaveDesign where
  plane_jet J k hk S w hu hs h ht := by
    obtain ⟨p, hp, hS, he⟩ := Tiny.pure_mem J k hu hs ht
    refine ⟨p, hp, hS, ?_⟩
    rw [Taylor.cut, ← Taylor.unpack_pack, he, Taylor.unpack_pack]
    exact (((Taylor.isHom_dot_pow _).isPoly.mono hk).smul_const h).part_eq

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Profile.Lab.waveTheory
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Profile.Lab.waveDesign

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
