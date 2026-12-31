module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieStir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierTorus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Auction.Price

/-!
# Cap kernel estimates

Prove the `stir` and `axial` estimates. Both are consequences of a
toroidal version of `Amp.estimate` on the packet window.

* If the modes of a smooth compactly supported family have priced jets
  summable on a lattice, so does its sampled sum on the dual lattice, by
  Poisson summation.
* Integration by parts estimates these modes. We give a flexible version
  with a window width and an optional axial direction.
* `toroidal` uses a linear change of variable in each Fourier integral;
  only then do we freeze the phase and estimate jets. Rapid decay absorbs
  other periods in the Poisson formula.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Caps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix Ultra.Auction Ultra.Grow Ultra.JGrow

open Ultra Micro MeasureTheory _root_.Filter _root_.Set
open scoped _root_.ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix

local notation "τ" => 2 * Real.pi

def dp : V 4 →L[ℝ] V 4 →L[ℝ] ℝ := dotProductB

def mv : Mat 4 4 →L[ℝ] V 4 →L[ℝ] V 4 := mulVecB

def tp : Mat 4 4 →L[ℝ] Mat 4 4 := transposeL

section

/-! ## Packed families -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Pack (R : ℝ) (f : E → V 4 → F) : Prop where
  cd : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry f) (0, z)
  support : ∀ᶠ v in 𝓝 0, ∀ z, R < ‖z‖ → f v z = 0

variable {R : ℝ} {f : E → V 4 → F}

/-- Fourier integral against phase −θ. -/
def mode (θ : V 4) (f : E → V 4 → F) (v : E) := ft (f v) θ

def ph (θ z : V 4) := cis (-(θ ⬝ᵥ z))

def ball (R : ℝ) := Metric.closedBall (0 : V 4) R

@[simp] lemma mem_ball {z : V 4} : z ∈ ball R ↔ ‖z‖ ≤ R := by simp [ball]

lemma compact (R) : IsCompact (ball R) := isCompact_closedBall ..

lemma ph_cd (θ) : ContDiff ℝ ∞ (ph θ) :=
  contDiff_cis.comp (dp θ).contDiff.neg

@[simp] lemma norm_ph (θ z) : ‖ph θ z‖ = 1 := by simp [ph]

namespace Pack

variable (h : Pack R f) (θ : V 4)
include h

lemma integrand_cd (z) :
    ContDiffAt ℝ ∞ (fun w : E × V 4 => ph θ w.2 • f w.1 w.2) (0, z) :=
  ((ph_cd θ).comp contDiff_snd).contDiffAt.smul (h.cd z)

lemma mode_eq :
    mode θ f =ᶠ[𝓝 0] fun v => ∫ z in ball R, ph θ z • f v z := by
  filter_upwards [h.support] with v hv
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [hv z (by simpa using hz), smul_zero]

lemma mode_cd : ContDiffAt ℝ ∞ (mode θ f) 0 :=
  (contDiffAt_setIntegral_compact (compact R) (fun _ _ => h.integrand_cd θ _) (by decide)).congr_of_eventuallyEq
    (h.mode_eq θ)

def column (j : ℕ) (f : E → V 4 → F) (z : V 4) := iteratedFDeriv ℝ j (fun v => f v z) 0

omit h in
private lemma continuous_param {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → V 4 → G} (hg : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry g) (0, z)) (j : ℕ) :
    Continuous (fun z => iteratedFDeriv ℝ j (fun v => g v z) 0) := by
  induction j generalizing G with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.continuous.comp
      (continuous_iff_continuousAt.mpr fun z =>
        (hg z).continuousAt.comp (f := fun z => (0, z)) (continuousAt_const.prodMk continuousAt_id))
  | succ j ih =>
    let r v z := fderiv ℝ (fun v => g v z) v
    have h : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry r) (0, z) :=
      fun z => ContDiffAt.fderiv (f := fun w : E × V 4 => fun v => g v w.2)
        ((hg z).comp ((0, z), 0) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv ℝ (fun _ => E) G).symm.continuous.comp (ih h)

lemma column_cont (j : ℕ) : Continuous (column j f) :=
  continuous_param h.cd j

lemma col_off (j : ℕ) (z) (hz : R < ‖z‖) : column j f z = 0 := by
  have e : (fun v => f v z) =ᶠ[𝓝 0] 0 :=
    h.support.mono fun _ hv => hv z hz
  simp [column, (e.iteratedFDeriv ℝ j).self_of_nhds]

lemma deriv_mode (j : ℕ) :
    iteratedFDeriv ℝ j (mode θ f) 0 = ft (column j f) θ := by
  have hj : (j : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  rw [((h.mode_eq θ).iteratedFDeriv ℝ j).self_of_nhds,
    iteratedFDeriv_setIntegral_compact (compact R)
      (m := j) (f := fun v z => ph θ z • f v z) (fun z _ => (h.integrand_cd θ z).of_le hj)]
  change _ = ∫ z, ph θ z • column j f z
  have e (z) :
      iteratedFDeriv ℝ j (fun v => ph θ z • f v z) 0 = ph θ z • column j f z := by
    exact (ContinuousLinearMap.lsmul ℝ ℂ (ph θ z)).iteratedFDeriv_comp_left (i := j)
      ((h.cd z).comp (f := fun v => (v, z)) _ (contDiffAt_id.prodMk contDiffAt_const)) hj
  simp only [e]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [h.col_off _ z (by simpa using hz), smul_zero]

lemma slice_cd (z) : ContDiffAt ℝ ∞ (fun v => f v z) 0 :=
  (h.cd z).comp (f := fun v => (v, z)) 0 (contDiffAt_id.prodMk contDiffAt_const)

end Pack

def sample (f : E → V 4 → F) (v : E) := ∑' l, f v (grid l)

def cells (R : ℝ) := freqBall 4 (2*Real.pi*R)

lemma Pack.sample_eq (h : Pack R f) :
    sample f =ᶠ[𝓝 0] ∑ l ∈ cells R, fun v => f v (grid l) := by
  filter_upwards [h.support] with v hv
  simp only [sample, Finset.sum_apply]
  refine tsum_eq_sum fun l hl => hv _ ?_
  rw [cells, mem_freqBall, norm_freq, ← norm_grid] at hl
  exact lt_of_not_ge fun hi => hl (mul_le_mul_of_nonneg_left hi (by positivity))

lemma Pack.sample_cd (h : Pack R f) :
    ContDiffAt ℝ ∞ (sample f) 0 := by
  apply ContDiffAt.congr_of_eventuallyEq _ h.sample_eq
  rw [Finset.sum_fn]
  exact ContDiffAt.sum fun _ _ => h.slice_cd _

lemma Pack.sample_deriv (h : Pack R f) (j : ℕ) :
    iteratedFDeriv ℝ j (sample f) 0 = ∑ l ∈ cells R, Pack.column j f (grid l) :=
  ((h.sample_eq.iteratedFDeriv ℝ j).self_of_nhds).trans
    (iteratedFDeriv_sum_apply fun _ _ => (h.slice_cd _).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Poisson estimate for a compactly supported continuous function,
finite sum on the left. -/
lemma poisson [CompleteSpace F] {g : V 4 → F} (hc : Continuous g)
    (hs : ∀ z, R < ‖z‖ → g z = 0)
    {w : Λ 4 → ℝ} (hw : Summable w) (hb : ∀ l, ‖ft g (freq l)‖ ≤ w l) :
    ‖∑ l ∈ cells R, g (grid l)‖ ≤ ∑' l, w l := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℂ (∑ l ∈ cells R, g (grid l))
  have off (z) (hz : R < ‖z‖) : (L ∘ g) z = 0 := by simp [hs z hz]
  have ss : HasCompactSupport (L ∘ g) :=
    .of_support_subset_isCompact (compact R) (fun z hz => mem_ball.mpr
      (not_lt.mp (fun h => hz (off z h))))
  have hw' (l) : ‖ft (L ∘ g) (freq l)‖ ≤ w l := by
    have hi : Integrable (fun z => ph (freq l) z • g z) := by
      apply ((ph_cd _).continuous.smul hc).integrable_of_hasCompactSupport
      refine .of_support_subset_isCompact (compact R) (fun z hz => ?_)
      by_contra h
      exact hz (by simp [hs z (by simpa using h)])
    have e := L.integral_comp_comm hi
    simp only [map_smul] at e
    change ‖∫ z, ph (freq l) z • L (g z)‖ ≤ _
    rw [e]
    exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hb l))
  have hsum := hw.of_norm_bounded hw'
  have eq := congrFun (synth_ft_period ss (L.continuous.comp hc) hsum) 0
  rw [periodSum_as_sum (r := 0) (fun z hz => not_lt.mp (fun h => hz (off z h))) (by simp)] at eq
  simp only [add_zero, zero_add, Function.comp_apply, ← map_sum] at eq
  have e := (norm_synth_le hsum 0).trans (hsum.norm.tsum_le_tsum hw' hw)
  rw [eq] at e
  rw [cells] at he
  rw [he] at e
  simpa [cells] using e

lemma Pack.sample_norm [CompleteSpace F] (h : Pack R f) (k : ℕ)
    {w : Λ 4 → ℝ} (hw : Summable w)
    (hb : ∀ l, jnorm k (mode (freq l) f) 0 ≤ w l) :
    jnorm k (sample f) 0 ≤ ∑' l, w l := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [h.sample_deriv]
  refine poisson (h.column_cont j) (h.col_off j) hw (fun l => ?_)
  rw [← h.deriv_mode]
  exact (iteratedFDeriv_le_jnorm hj).trans (hb l)

/-- Poisson, in the priced jet calculus. No uniformity in neighborhood
sizes with respect to mode index is needed here: above we apply Poisson
to the derivative at the point. -/
lemma sample_jet [CompleteSpace F]
    {b : Budget} {R B : Hy ℝ} {f : Hy (E → V 4 → F)} (h : Ev (Pack R f))
    (hmode : ∀ l : Hy (Λ 4), CapJet b (B * sob (-6) l) (mode (freq l) f)) :
    CapJet b B (sample f) := by
  refine ⟨fun k => ?_, fun _ => h.mono (fun h => h.sample_cd)⟩
  obtain ⟨C, hC, _, hB⟩ := jetAt_uniform b (fun _ => True) (fun _ => k)
    (fun l => B * sob (-6) l) (fun l => mode (freq l) f) (fun _ => 0) fun l _ =>
      (hmode l).jet k
  have w : Summable (sob (-6) : Λ 4 → ℝ) := summable_sob (by norm_num)
  apply JetAt.of_bound (B := (C * |B|) * ∑' l : Λ 4, sob (-6) l) (by ugrow [hC])
  filter_upwards [h, hB] with i hp hb
  refine ⟨hp.sample_cd.of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  rw [← tsum_mul_left]
  refine hp.sample_norm k (w.mul_left _) (fun l => ((hb l trivial).2).trans ?_)
  rw [abs_mul, abs_of_pos ((sob (-6)).pos _), mul_assoc]

lemma Pack.mode_norm (h : Pack R f) (k : ℕ) (θ : V 4) {w : V 4 → ℝ}
    (hw : IntegrableOn w (ball R))
    (hb : ∀ z ∈ ball R, jnorm k (fun v => f v z) 0 ≤ w z) :
    jnorm k (mode θ f) 0 ≤ ∫ z in ball R, w z := by
  refine jnorm_le_iff.mpr fun j hj => ?_
  rw [h.deriv_mode]
  change ‖∫ z, ph θ z • Pack.column j f z‖ ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball R)]
  · refine norm_integral_le_of_norm_le hw ?_
    filter_upwards [ae_restrict_mem (compact R).measurableSet] with z hz
    rw [norm_smul, norm_ph, one_mul]
    exact (iteratedFDeriv_le_jnorm hj).trans (hb z hz)
  · intro z hz
    rw [h.col_off _ z (by simpa using hz), smul_zero]

lemma mode_jet
    {b : Budget} {R B : Hy ℝ} {f : Hy (E → V 4 → F)} (h : Ev (Pack R f))
    {w : Hy (V 4 → ℝ)} (hw : Ev (IntegrableOn w (ball R)))
    (hb : ∀ z : Hy (V 4), Ev (z ∈ ball R) →
      CapJet b (B * w z) (fun v => f v z)) (θ : Hy (V 4)) :
    CapJet b (B * ∫ z in ball R, |w z|) (mode θ f) := by
  refine ⟨fun k => ?_, fun _ => h.mono (fun h => h.mode_cd _)⟩
  obtain ⟨C, hC, _, hB⟩ := jetAt_uniform b _ (fun _ => k) (fun z => B * w z)
    (fun z v => f v z) (fun _ => 0) fun z hz => (hb z hz).jet k
  apply JetAt.of_bound (B := (C * |B|) * ∫ z in ball R, |w z|) (by ugrow [hC])
  filter_upwards [h, hB, hw] with i hp hb hw
  refine ⟨(hp.mode_cd _).of_le (WithTop.coe_le_coe.mpr le_top), ?_⟩
  rw [← integral_const_mul]
  refine hp.mode_norm k _ (hw.integrable.abs.const_mul _) (fun z hz => ((hb z hz).2).trans ?_)
  rw [abs_mul, mul_assoc]

/-! ## Mode integration by parts -/

def dZ (u : V 4) (f : E → V 4 → F) (v : E) (z : V 4) :=
  fderiv ℝ (f v) z u

lemma Pack.dz (h : Pack R f) (u) : Pack R (dZ u f) := by
  constructor
  · intro z
    exact (ContDiffAt.fderiv (f := fun y : E × V 4 => f y.1)
      ((h.cd z).comp ((0, z), z) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (by simp)).clm_apply contDiffAt_const
  · filter_upwards [h.support] with v hv z hz
    have e : f v =ᶠ[𝓝 z] 0 :=
      (continuousAt_id.norm.eventually (lt_mem_nhds hz)).mono fun _ h => hv _ h
    simp [dZ, e.fderiv_eq]

lemma Pack.diff (h : Pack R f) :
    ∀ᶠ v in 𝓝 0, Differentiable ℝ (f v) := by
  have hc : ∀ᶠ v in 𝓝 0, ∀ z ∈ ball R, ContDiffAt ℝ 1 (Function.uncurry f) (v, z) :=
    (compact R).eventually_forall_of_forall_eventually fun z _ =>
      ((h.cd z).of_le (by decide)).eventually (by decide)
  filter_upwards [hc, h.support] with v hc hv z
  by_cases hm : z ∈ ball R
  · exact ((hc _ hm).comp z (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)
  · exact (differentiableAt_const 0).congr_of_eventuallyEq
      ((continuousAt_id.norm.eventually (lt_mem_nhds (by simpa using hm))).mono fun _ h => hv _ h)

lemma Pack.integrable (h : Pack R f) (θ) :
    ∀ᶠ v in 𝓝 0, Integrable (fun z => ph θ z • f v z) := by
  filter_upwards [h.diff, h.support] with v hd hv
  apply ((ph_cd _).continuous.smul hd.continuous).integrable_of_hasCompactSupport
  refine .of_support_subset_isCompact (compact R) (fun z hz => ?_)
  by_contra h
  exact hz (by simp [hv z (by simpa using h)])

lemma Pack.ibp (h : Pack R f) (u θ : V 4) :
    mode θ (dZ u f) =ᶠ[𝓝 0] (Complex.I * (θ ⬝ᵥ u : ℝ)) • mode θ f := by
  let c : ℂ := Complex.I * (θ ⬝ᵥ u : ℝ)
  have dg (z) : fderiv ℝ (ph θ) z u = -c * ph θ z := by
    rw [show ph θ = cis ∘ ⇑(-(dp θ)) from rfl,
      ((hasDerivAt_cis _).hasFDerivAt.comp z (-(dp θ)).hasFDerivAt).fderiv]
    change (-(θ ⬝ᵥ u)) • (Complex.I * ph θ z) = _
    rw [Complex.real_smul, Complex.ofReal_neg, neg_mul, neg_mul, ← mul_assoc, mul_comm _ Complex.I]
    rfl
  filter_upwards [h.diff, h.integrable θ, (h.dz u).integrable θ] with v hd hi hj
  have hk : Integrable (fun z => fderiv ℝ (ph θ) z u • f v z) := by
    simp_rw [dg, mul_smul (-c)]
    exact hi.smul (-c)
  refine (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hk hj hi
    (fun z _ => (ph_cd θ).differentiable (by decide) z) (fun z _ => hd z)).trans ?_
  simp_rw [dg, mul_smul (-c), integral_smul, neg_smul, neg_neg]
  rfl

/-! ## Window estimate -/

abbrev Test := ℝ × V 4

def slit (π : V 4) (r : ℝ) : Test →L[ℝ] V 4 :=
  (ContinuousLinearMap.fst ℝ ℝ (V 4)).smulRight π + r • ContinuousLinearMap.snd ..

lemma slit_apply (π) (r) (z) : slit π r z = z.1 • π + r • z.2 := rfl

def view (π : V 4) (g : V 4 → ℝ) (z : V 4) (f : E → V 4 → F) (w : E × Test) :=
  f w.1 (z + slit π (g z) w.2)

lemma smooth_of_view {π : V 4} {g : V 4 → ℝ} {z : V 4} (hg : g z ≠ 0)
    (hv : ContDiffAt ℝ ∞ (view π g z f) 0) :
    ContDiffAt ℝ ∞ (Function.uncurry f) (0, z) := by
  let ret (w : E × V 4) := (w.1, (0 : ℝ), (g z)⁻¹ • (w.2 - z))
  have e : Function.uncurry f = view π g z f ∘ ret := by
    ext w
    simp [Function.uncurry, view, ret, slit_apply, smul_inv_smul₀ hg]
  have r : ret (0, z) = 0 := by simp [ret]
  rw [← r] at hv
  rw [e]
  exact hv.comp _ (contDiffAt_fst.prodMk (contDiffAt_const.prodMk
    ((contDiffAt_snd.sub contDiffAt_const).const_smul _)))

lemma dz_view {π : V 4} {g : V 4 → ℝ} {z u : V 4} {s : Test}
    (h : Pack R f) (hu : slit π (g z) s = u) :
    view π g z (dZ u f) =ᶠ[𝓝 0] fun w => fderiv ℝ (view π g z f) w (0, s) := by
  have c : ContDiffAt ℝ 1 (view π g z f) 0 := by
    apply ContDiffAt.comp (f := fun w : E × Test => (w.1, z + slit π (g z) w.2))
      (g := Function.uncurry f)
    · simpa using (h.cd z).of_le (show (1 : ℕ∞ω) ≤ ∞ by decide)
    · exact contDiffAt_fst.prodMk (contDiffAt_const.add ((slit ..).contDiff.comp contDiff_snd).contDiffAt)
  filter_upwards [continuousAt_fst.eventually h.diff, c.eventually (by decide)] with w hd c
  have d := (c.differentiableAt (by decide)).hasFDerivAt.comp (f := fun z => (w.1, z)) w.2
    ((hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id _))
  have d' := (hd (z + slit π (g z) w.2)).hasFDerivAt.comp w.2
    ((slit π (g z)).hasFDerivAt.const_add z)
  rw [← hu]
  exact DFunLike.congr_fun (d'.unique d) s

/-- Frequency window of the symbol at z. The ball radius R is a support
bound, g is the cap width (always ≥a), W a price for integrating up to
T inverse powers. -/
structure Window (R a : Hy ℝ) (g : Hy (V 4 → ℝ)) (T : ℕ) (W : Hy ℝ) : Prop where
  pos : Ev (0 < a)
  lower : Ev (∀ z, a ≤ g z)
  integrable (t : ℕ) : Ev (IntegrableOn (fun z => (g z ^ t)⁻¹) (ball R))
  integral (t : ℕ) (ht : t ≤ T) : (∫ z in ball R, |(g z ^ t)⁻¹|) ≲ W

/-- Amplitude family whose jets are priced on the window scale in the
z variable, but on the *unit* scale in the π direction and all
parameter directions. -/
structure Amp (b : Budget) (R B : Hy ℝ) (π : Hy (V 4)) (g : Hy (V 4 → ℝ))
    (t : ℕ) (f : Hy (E → V 4 → F)) : Prop where
  pack : Ev (Pack R f)
  jet (z : Hy (V 4)) (hz : Ev (z ∈ ball R)) :
    CapJet b (B / g z ^ t) (view π g z f)

section
variable {b : Budget} {R B W a : Hy ℝ} {π : Hy (V 4)} {g : Hy (V 4 → ℝ)}
  {t T : ℕ} {f : Hy (E → V 4 → F)}

lemma Window.nz (p : Window R a g T W) (z : Hy (V 4)) : Ev (0 < g z) :=
  p.lower.mp (p.pos.mono fun h h' => h.trans_le (h' _))

lemma Window.amp (p : Window R a g T W)
    (hs : Ev (∀ᶠ v in 𝓝 0, ∀ z, R < ‖z‖ → f v z = 0))
    (hj : ∀ z : Hy (V 4), Ev (z ∈ ball R) →
      CapJet b (B / g z ^ t) (view π g z f)) :
    Amp b R B π g t f := by
  refine ⟨?_, hj⟩
  have hc : Ev (∀ z ∈ ball R, ContDiffAt ℝ ∞ (Function.uncurry f) (0, z)) :=
    ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      (p.nz z).mp ((hj z hz).sm.mono fun hv h => smooth_of_view h.ne' hv)
  filter_upwards [hs, hc] with i hs hc
  refine ⟨fun z => ?_, hs⟩
  by_cases h : z ∈ ball R
  · exact hc z h
  · refine contDiffAt_const (c := (0:F)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hs, continuousAt_snd.norm.eventually
      (lt_mem_nhds (show R < ‖z‖ by simpa using h))] with y hy he
    exact hy y.2 he

namespace Amp

lemma next (h : Amp b R B π g t f) (m : ℕ) (u : Hy (V 4))
    (hu : ∀ z : Hy (V 4), ∃ s : Hy Test, Ev (slit π (g z) s = u) ∧
        (‖s‖ * (B / g z ^ t)) ≲[b] B / g z ^ m) :
    Amp b R B π g m (dZ u f) := by
  refine ⟨h.pack.mono (fun hp => hp.dz _), fun z hz => ?_⟩
  obtain ⟨s, e, hs⟩ := hu z
  have jc : CapJet b ‖s‖ (fun _ : E × Test => ((0:E), s)) :=
    JAt.const (by simp only [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]; exact .rfl)
  apply (((h.jet z hz).fderiv.clm_apply jc).mono ?_).congr
  · exact e.mp (h.pack.mono fun hp => dz_view hp)
  · ugrow [hs]

lemma next_ax (h : Amp b R B π g t f) :
    Amp b R B π g t (dZ π f) := by
  refine h.next _ _ (fun z => ⟨(1, 0), .of_forall (by simp [slit_apply]), ?_⟩)
  simp [Prod.norm_mk]
  exact .rfl

lemma next_dir (h : Amp b R B π g t f) (p : Window R a g T W)
    (u : Hy (V 4)) (m : ℕ)
    (hu : ∀ z : Hy (V 4), ((g z)⁻¹ * ‖u‖) * (B / g z ^ t) ≲[b] B / g z ^ m) :
    Amp b R B π g m (dZ u f) := by
  refine h.next _ _ fun z => ⟨(0, (g z)⁻¹ • u),
    (p.nz z).mono (fun hn => by simp [slit_apply, smul_inv_smul₀ hn.ne']), ?_⟩
  simp only [Prod.norm_mk, norm_zero, norm_smul]
  aprice [hu z]

lemma next_small (h : Amp b R B π g t f) (p : Window R a g T W)
    (u : Hy (V 4)) (hu : ‖u‖ ≲ a) :
    Amp b R B π g t (dZ u f) :=
  h.next_dir p _ _ fun z => by
    have ha : Ev (a ≤ g z) := p.lower.mono fun hl => hl _
    aprice [hu, p.pos, ha]

lemma next_loss (h : Amp b R B π g t f) (p : Window R a g T W)
    (u : Hy (V 4)) (hu : ‖u‖ ≲ 1) :
    Amp b R B π g (t+1) (dZ u f) :=
  h.next_dir p _ _ fun _ => by simp_rw [pow_succ]; ugrow [hu]

lemma base (h : Amp b R B π g t f) (p : Window R a g T W) (ht : t ≤ T)
    (θ : Hy (V 4)) :
    CapJet b (B * W) (mode θ f) := by
  refine (mode_jet h.pack (p.integrable t) (B := B) ?_ θ).mono (by ugrow [p.integral t ht])
  intro z hz
  have jc : CapJet b 1 (fun v : E => (v, (0 : Test))) := by
    jgrow []
  simp only [← div_eq_mul_inv]
  apply (jc.comp_left (h.jet z hz)).congr
  exact .of_forall <| Eventually.of_forall fun v => by simp [view]

lemma gain (h : Amp b R B π g t f) (θ u : Hy (V 4)) {P X : Hy ℝ}
    (hp : Ev (1 ≤ P)) (hP : P ≲ 1 + |θ ⬝ᵥ u|)
    (hx : CapJet b X (mode θ f)) (hy : CapJet b X (mode θ (dZ u f))) :
    CapJet b (X / P) (mode θ f) := by
  by_cases sm : P ≲ 1
  · exact hx.mono (by aprice [hp, sm])
  let c : Hy ℂ := Complex.I * ((θ ⬝ᵥ u : ℝ) : ℂ)
  have he : Ev (‖c‖ = |θ ⬝ᵥ u|) := .of_forall (by simp [c])
  have hn : Ev (c ≠ 0) := by
    have : Ev (0 < ‖c‖) := by aprice [he, hp, hP, sm]
    exact this.mono fun h => norm_pos_iff.mp h
  have jc : CapJet b (P⁻¹) (fun _ : E => c⁻¹) := by
    refine JAt.const ?_
    simp only [norm_inv]
    aprice [he, hp, hP, sm]
  refine ((jc.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) hy).mono (by ugrow [])).congr ?_
  filter_upwards [h.pack, hn] with i hp hc
  filter_upwards [hp.ibp u θ] with x e
  rw [e]
  exact (inv_smul_smul₀ hc _).symm

lemma maxCoord (θ : V 4) : ∃ i, ‖θ‖ ≤ |θ i| := by
  obtain ⟨i, h⟩ := Finite.exists_max (fun i => ‖θ i‖)
  exact ⟨i, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr h⟩

lemma rapid (p : Window R a g T W) (θ : Hy (V 4))
    (h : Amp b R B π g t f) (ht : t ≤ T) (N : ℕ) :
    CapJet b (B * W / (1 + a * ‖θ‖ + |π ⬝ᵥ θ|) ^ N) (mode θ f) := by
  induction N generalizing f with
  | zero =>
    simpa only [pow_zero, div_one] using h.base p ht θ
  | succ N ih =>
    simp only [pow_succ, div_mul_eq_div_div]
    have hp : Ev (1 ≤ 1 + a * ‖θ‖ + |π ⬝ᵥ θ|) := by aprice [p.pos]
    by_cases ax : a * ‖θ‖ ≲ |π ⬝ᵥ θ|
    · refine h.gain θ π hp ?_ (ih h) (ih h.next_ax)
      have : Ev (θ ⬝ᵥ π = π ⬝ᵥ θ) := .of_forall (dotProduct_comm ..)
      aprice [ax, this]
    obtain ⟨i, hi⟩ : ∃ i : Hy (Fin 4), Ev (‖θ‖ ≤ |θ i|) :=
      ev_exists.mp (.of_forall <| maxCoord θ)
    let u : Hy (V 4) := Pi.single i a
    have hu : ‖u‖ ≲ a := by simp only [u, Pi.norm_single]; ugrow []
    refine h.gain θ u hp ?_ (ih h) (ih (h.next_small p _ hu))
    simp only [u, dotProduct_single]
    aprice [ax, hi]

/-- Integrating against the frozen phase. Rapid decay by integration
by parts, in mismatch on the narrow scale (factor a) or axial mismatch.
The m extra powers use up the room in the window integral (the ∂z
costs them inverse widths). -/
lemma estimate (p : Window R a g T W) (θ : Hy (V 4))
    (h : Amp b R B π g t f) (N m : ℕ) (ht : t + m ≤ T) :
    CapJet b (B * W / (1 + a * ‖θ‖ + |π ⬝ᵥ θ|) ^ N / (1 + ‖θ‖) ^ m) (mode θ f) := by
  induction m generalizing f t with
  | zero =>
    simpa only [pow_zero, div_one] using h.rapid p θ ht N
  | succ m ih =>
    obtain ⟨i, hi⟩ : ∃ i : Hy (Fin 4), Ev (‖θ‖ ≤ |θ i|) :=
      ev_exists.mp (.of_forall <| maxCoord θ)
    let u : Hy (V 4) := Pi.single i 1
    have hu : ‖u‖ ≲ 1 := by simp only [u, Pi.norm_single, norm_one]; exact .rfl
    simp only [pow_succ, div_mul_eq_div_div]
    refine h.gain θ u (.of_forall <| le_add_of_nonneg_right (norm_nonneg _)) ?_
      (ih h (by omega)) (ih (h.next_loss p _ hu) (by omega))
    simp only [u, dotProduct_single, mul_one]
    aprice [hi]

end Amp
end

/-! ## Axial windows -/

open Matrix

lemma mat_cont (M : Mat 4 4) : Continuous M.mulVec :=
  (mv M).continuous

/-- Linear change of variables for a compact integral. -/
lemma subst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : V 4 → G)
    {M : Mat 4 4} (hM : M.det ≠ 0) (s : Set (V 4)) :
    ∫ y in s, f y = |M.det| • ∫ x in M.mulVec ⁻¹' s, f (M *ᵥ x) := by
  have he := (mat_cont M).measurableEmbedding (mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)))
  rw [← he.setIntegral_map f]
  change _ = _ • ∫ y in s, f y ∂Measure.map (toLin' M) volume
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    smul_inv_smul₀ (abs_ne_zero.mpr hM)]

namespace Axis

def turn (π : V 4) (i : Fin 4) : Mat 4 4 :=
  toLin'.symm
    { toFun := fun z j => if j = i then -z i else z j - z i * (π j / π i)
      map_add' := fun z w => by funext j; simp; split <;> ring
      map_smul' := fun t z => by funext j; simp; split <;> ring }

variable (π : V 4) (i : Fin 4)

lemma turned (z : V 4) (j : Fin 4) :
    (turn π i *ᵥ z) j = if j = i then -z i else z j - z i * (π j / π i) := by
  change (toLin' (turn π i) z) j = _
  rw [turn, LinearEquiv.apply_symm_apply]; rfl

lemma twice (z : V 4) : turn π i *ᵥ (turn π i *ᵥ z) = z := by
  funext j; simp only [turned, ite_true]
  split
  · subst j; rw [neg_neg]
  · ring

lemma det : |(turn π i).det| = 1 := by
  have e : turn π i * turn π i = 1 :=
    toLin'.injective (LinearMap.ext fun z => by simpa [← mulVec_mulVec] using twice π i z)
  have hd := congrArg Matrix.det e
  rw [det_mul, det_one] at hd
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by simpa [pow_two] using hd) |>.trans (abs_one)

variable {π i}

lemma bound (hi : ‖π‖ ≤ |π i|) (z : V 4) : ‖turn π i *ᵥ z‖ ≤ 2*‖z‖ := by
  have z0 (j) : |z j| ≤ ‖z‖ := norm_le_pi_norm z j
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*‖z‖)).mpr fun j => ?_
  rw [turned, Real.norm_eq_abs, two_mul]; split
  · rw [abs_neg]; exact (z0 _).trans (le_add_of_nonneg_right (norm_nonneg _))
  · refine (abs_sub _ _).trans (add_le_add (z0 _) ?_)
    rw [abs_mul, abs_div]
    exact (mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀
      ((norm_le_pi_norm π j).trans hi) (abs_nonneg _))).trans (z0 _)

lemma across (hi : ‖π‖ ≤ |π i|) (z : V 4) {j} (hj : j ≠ i) :
    |z j| ≤ 2 * axisGap (turn π i *ᵥ z) π := by
  have he : (turn π i *ᵥ π) j = 0 := by
    by_cases h0 : π i = 0
    · have : π = 0 := norm_le_zero_iff.mp (by simpa [h0] using hi)
      simp [this]
    rw [turned, ite_eq_right hj, mul_div_cancel₀ _ h0, sub_self]
  unfold axisGap
  generalize ((_ : ℝ) / (_ : ℝ)) = c
  have h := (norm_le_pi_norm _ j).trans (bound hi (turn π i *ᵥ z - c • π))
  rw [mulVec_sub, twice, mulVec_smul, Pi.sub_apply, Pi.smul_apply, he, smul_zero, sub_zero] at h
  exact h

lemma prod3 {K : Type*} [CommMonoid K] (i : Fin 4) (s t : K) :
    (∏ j, if j = i then s else t) = s * t^3 := by
  erw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [ite_eq_left rfl]
  congr 1
  refine (Finset.prod_congr rfl (g := fun _ => t)
    (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)).trans ?_
  simp

variable {a : ℝ}

def row (a x : ℝ) := 2 / (a + |x|)

lemma row_cont (ha : 0 < a) : Continuous (row a) :=
  continuous_const.div (continuous_const.add continuous_norm) fun _ => by positivity

lemma row_integral {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (∫ x in Icc (-r) r, row a x) = 4 * Real.log ((a+r)/a) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have left : ∫ x in -r..0, row a x = ∫ x in 0..r, row a x := by
    simpa [row] using (intervalIntegral.integral_comp_neg (row a) (a := 0) (b := r)).symm
  have hd (x : ℝ) (hx : x ∈ uIcc 0 r) :
      HasDerivAt (fun y => 2 * Real.log (a+y)) (row a x) x := by
    rw [uIcc_of_le hr] at hx
    simpa [row, abs_of_nonneg hx.1, div_eq_mul_inv] using
      (((hasDerivAt_id' x).const_add a).log (by have := hx.1; positivity)).const_mul 2
  rw [← intervalIntegral.integral_add_adjacent_intervals ((row_cont ha).intervalIntegrable (-r) 0)
      ((row_cont ha).intervalIntegrable ..), left,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((row_cont ha).intervalIntegrable ..),
    add_zero, Real.log_div (by positivity) ha.ne']
  ring

lemma product_integral (i : Fin 4) {r : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    (∫ z in ball r, ∏ j, if j = i then (1:ℝ) else row a (z j)) =
      (2 * r) * (4 * Real.log ((a+r)/a)) ^ 3 := by
  have e : ball r = univ.pi (fun _ => Icc (-r) r) := by
    ext
    simp [pi_norm_le_iff_of_nonneg hr, abs_le]
    exact forall_and
  rw [e]
  change ∫ z, _ ∂((Measure.pi _).restrict _) = _
  rw [Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun j x => if j = i then (1:ℝ) else row a x),
    ← prod3 i]
  refine Finset.prod_congr rfl fun j _ => ?_
  split
  · simp [Measure.real, Real.volume_Icc, two_mul, hr]
  · exact row_integral hr ha

def width (a : ℝ) (π z : V 4) := a + axisGap z π

def cost (a : ℝ) (π : V 4) (t : ℕ) (z : V 4) := |(width a π z ^ t)⁻¹|

lemma width_lower (a) (π z) : a ≤ width a π z :=
  le_add_of_nonneg_right (norm_nonneg _)

lemma cont (ha : 0 < a) (π : V 4) (t : ℕ) :
    Continuous (cost a π t) := by
  have c : Continuous (width a π) := by unfold width axisGap dotProduct; fun_prop
  exact ((c.pow _).inv₀ fun z => pow_ne_zero _ (ha.trans_le (width_lower a π z)).ne').abs

lemma integral (π : V 4) (ha : 0 < a) (hr : 0 ≤ R) (t : ℕ) (ht : t ≤ 3) :
    (∫ z in ball R, cost a π t z) ≤
      volume.real (ball R) + (2 * (2 * R)) * (4 * Real.log ((a+2*R)/a)) ^ 3 := by
  let f := cost a π 3
  have cf := cont ha π 3
  have h : (∫ z in ball R, cost a π t z) ≤ ∫ z in ball R, 1 + f z := by
    refine setIntegral_mono_on ((cont ha π t).continuousOn.integrableOn_compact (compact R))
      ((continuous_const.add cf).continuousOn.integrableOn_compact (compact R))
      (compact R).measurableSet (fun z _ => ?_)
    unfold f cost
    rw [← inv_pow, ← inv_pow, abs_pow, abs_pow]
    rcases le_total |(width a π z)⁻¹| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (by simp)
    · exact (pow_le_pow_right₀ h ht).trans (by simp)
  refine h.trans ?_
  rw [integral_add ((continuous_const.continuousOn.integrableOn_compact (compact R)))
      (cf.continuousOn.integrableOn_compact (compact R)), setIntegral_const, smul_eq_mul,
    mul_one, add_le_add_iff_left]
  obtain ⟨i, hi⟩ := Amp.maxCoord π
  have n : (turn π i).det ≠ 0 := abs_pos.mp (by rw [det]; exact zero_lt_one)
  rw [subst _ n, det, one_smul]
  have cg := (cf.comp (mat_cont (turn π i))).continuousOn.integrableOn_compact
    (μ := volume) (compact (2*R))
  have sub : (turn π i).mulVec ⁻¹' ball R ⊆ ball (2*R) := by
    intro z hz
    apply mem_ball.mpr
    rw [← twice π i z]
    exact (bound hi _).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hz) (by norm_num))
  refine (setIntegral_mono_set cg (Eventually.of_forall fun _ => abs_nonneg _) sub.eventuallyLE).trans ?_
  have cp : Continuous (fun z : V 4 => ∏ j, if j = i then 1 else row a (z j)) := by
    apply continuous_finsetProd
    intro j _
    split
    · exact continuous_const
    · exact (row_cont ha).comp (continuous_apply _)
  rw [← product_integral i (by positivity) ha]
  refine setIntegral_mono_on cg (cp.continuousOn.integrableOn_compact (compact _))
    (compact _).measurableSet (fun z _ => ?_)
  let c := width a π (turn π i *ᵥ z)
  have hc : 0 < c := ha.trans_le (width_lower ..)
  change |(c ^ 3)⁻¹| ≤ _
  rw [← inv_pow, abs_of_pos (by positivity), ← one_mul (c⁻¹ ^ 3), ← prod3 i]
  refine Finset.prod_le_prod₀ (fun _ _ => by split <;> positivity) fun j _ => ?_
  split
  · exact le_rfl
  · rename_i hj
    rw [← one_div, row, div_le_div_iff₀ hc (by positivity)]
    dsimp [c, width]
    linarith [across hi z hj]

end Axis

/-- Width comparable to distance to an axis plus a floor. We can
pay for three inverse powers with only logarithmic losses: see
`Axis.integral` (a linear shear and three 1d integrals). -/
lemma axial_window (R : ℝ) (hR : 0 ≤ R) (π : Hy (V 4)) {k a : Hy ℝ} (h : CapScales k a) :
    Window R a (Axis.width a π) 3 (Real.log (2 + k) ^ 3) := by
  refine ⟨h.a_pos, .of_forall (Axis.width_lower _ _), fun t => ?_, fun t ht => ?_⟩
  · filter_upwards [h.a_pos] with i ha
    have e : (fun z => (Axis.width a π z ^ t)⁻¹) = Axis.cost a π t :=
      funext fun z => (abs_of_pos (inv_pos.mpr (pow_pos (ha.trans_le (Axis.width_lower ..)) _))).symm
    rw [e]
    exact (Axis.cont ha π t).continuousOn.integrableOn_compact (compact R)
  · let v := volume.real (ball R)
    have hle : Ev (|(∫ z in ball R, Axis.cost a π t z)| ≤
        v + (2 * (2 * R)) * (4 * Real.log ((a+2*R)/a)) ^ 3) := by
      filter_upwards [h.a_pos] with i ha
      rw [abs_of_nonneg (show 0 ≤ ∫ z in ball R, Axis.cost a π t z from
        integral_nonneg (fun _ => abs_nonneg _))]
      exact Axis.integral π ha hR _ ht
    change (∫ z in ball R, Axis.cost a π t z) ≲ _
    have hx : (a+2*R)/a ≲ 2+k := by aprice [h.a_pos, h.a_le, h.k_pos, h.wide]
    have hl : Real.log ((a+2*R)/a) ≲ Real.log (2+k) := by aprice [hx, hR, h.a_pos, h.k_pos]
    have hr : 1 ≲ Real.log (2+k) := by aprice [h.k_pos]
    aprice [hle, hr, hl]

lemma plain_window (R : ℝ) {a : Hy ℝ} (ha : Ev (0 < a)) :
    Window R a (fun _ => a) 0 1 := by
  refine ⟨ha, .of_forall (fun _ => le_rfl), fun t => .of_forall
    (continuous_const.continuousOn.integrableOn_compact (compact R)), fun t ht => ?_⟩
  have : t = 0 := by omega
  simp only [this, pow_zero, inv_one, abs_one, setIntegral_const]
  ugrow []

end

open Matrix

/-! ## Scaling priced jets -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b : Budget}

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

-- Cf. ZoomAt.

lemma iter_scale (f : E → G) {r : ℝ} (hr : r ≠ 0) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => f (r • x)) =
    fun x => r^j • iteratedFDeriv ℝ j f (r • x) := by
  induction j with
  | zero => simp only [pow_zero, one_smul]; rfl
  | succ j ih =>
    funext x
    let := invertibleOfNonzero (pow_ne_zero j hr)
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left,
      Function.comp_apply, ih, show (fun x => r ^ j • iteratedFDeriv ℝ j f (r • x)) =
        (r ^ j) • fun x => iteratedFDeriv ℝ j f (r • x) from rfl,
      fderiv_const_smul_of_invertible, fderiv_comp_smul]
    rw [Function.comp_apply, pow_succ, ← mul_smul, map_smul]

variable {B r : Hy ℝ} {f : Hy (E → G)}

lemma cap_iter (h : CapJet b B f) (j : ℕ) :
    ‖iteratedFDeriv ℝ j f 0‖ ≲[b] B :=
  (h.jet j).iter (.of_forall le_rfl)

lemma cap_of_iter (hc : Ev (ContDiffAt ℝ ∞ f 0))
    (h : ∀ j : ℕ, ‖iteratedFDeriv ℝ j f 0‖ ≲[b] B) : CapJet b B f := by
  refine ⟨fun j => ⟨hc.mono (fun hc => hc.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩, fun _ => hc⟩
  induction j with
  | zero => simpa [jnorm_zero] using h 0
  | succ j ih =>
    simp only [jnorm_succ]
    aprice [ih, h (j+1)]

lemma scale_iter (hr : Ev (1 ≤ r)) (j : ℕ) :
    Ev (‖iteratedFDeriv ℝ j (fun x => f (r⁻¹ • x)) 0‖ =
      ‖iteratedFDeriv ℝ j f 0‖ / r ^ j) := by
  filter_upwards [hr] with i hi
  have hp := zero_lt_one.trans_le hi
  simp only [iter_scale _ (inv_ne_zero hp.ne'), smul_zero, norm_smul]
  rw [
    Real.norm_of_nonneg (by positivity), inv_pow, mul_comm, div_eq_mul_inv]

lemma shrink (hr : Ev (1 ≤ r)) (h : CapJet b B f) (h0 : Ev (f 0 = 0)) :
    CapJet b (B/r) (fun x => f (r⁻¹ • x)) := by
  refine cap_of_iter ?_ fun j => ?_
  · filter_upwards [h.sm] with i hi
    apply ContDiffAt.comp (g := f) (f := fun x => r⁻¹ • x)
    · simpa using hi
    exact contDiffAt_id.const_smul _
  · cases j with
    | zero =>
      have hz : Ev (‖f 0‖ = 0) := h0.mono fun e => by rw [e, norm_zero]
      simp only [norm_iteratedFDeriv_zero, smul_zero]
      ugrow [hz]
    | succ j =>
      aprice [hr, scale_iter (f := f) hr (j+1), cap_iter h (j+1)]

lemma unshrink (hr : Ev (1 ≤ r)) (hc : Ev (ContDiffAt ℝ ∞ f 0))
    (h : ∀ j : ℕ, CapJet b (B / r ^ j) (fun x => f (r⁻¹ • x))) :
    CapJet b B f :=
  cap_of_iter hc fun j => by
    aprice [hr, cap_iter (h j) j, scale_iter (f := f) hr j]

end

/-! ## Separation between periods and costs -/

def sep (a : ℝ) (π θ : V 4) := 1 + a * ‖θ‖ + |π ⬝ᵥ θ|
def carrier (k : ℝ) (D : V 4) (l : Λ 4) := k • (grid l - D)

lemma discreteness {l : Λ 4} (h : l ≠ 0) : 1 ≤ ‖grid l‖ := by
  rw [norm_grid]
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := Function.ne_iff.mp h
  refine le_trans ?_ (norm_le_pi_norm l i)
  rw [Int.norm_eq_abs]
  exact_mod_cast (show 1 ≤ |l i| by have := abs_pos.mpr hi; omega)

lemma lattice_bound {D : V 4} (h : ‖D‖ ≤ 0.9) (l : Λ 4) :
    ‖grid l‖ + ‖D‖ ≤ 20 * ‖grid l - D‖ ∧ ‖grid l‖ ≤ ‖grid l‖ ^ 2 := by
  rcases eq_or_ne l 0 with rfl|hl
  · have : grid (0 : Λ 4) = 0 := by ext; simp [grid]
    rw [this, norm_zero, zero_sub, norm_neg]
    constructor <;> linarith [norm_nonneg D]
  have := discreteness hl
  exact ⟨by linarith [norm_sub_norm_le (grid l) D], le_self_pow₀ this (by decide)⟩

variable {k a : Hy ℝ} {π : Hy (V 4)}

lemma dp_cost (x y : Hy (V 4)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  have h : Ev (|x ⬝ᵥ y| ≤ ‖dp‖ * ‖x‖ * ‖y‖) := .of_forall (dp.le_opNorm₂ _ _)
  ugrow [h]

structure Cost (k a : Hy ℝ) (π D : Hy (V 4)) (l : Hy (Λ 4)) (θ : Hy (V 4))
    (s : Hy ℝ) : Prop where
  one : Ev (1 ≤ s)
  change : k * (k⁻¹ + ‖D‖ ^ 2 + ‖grid l‖) ≲ s ^ 2
  summable : brk (freq l) ≲ s ^ 2
  plain : 1 + k * ‖D‖ ≲ 1 + ‖θ‖
  rapid : 1 + k * a * ‖D‖ + k * |π ⬝ᵥ D| ≲ s ^ 2

lemma costs (h : CapScales k a) (hp : ‖π‖ ≲ 1) {D : Hy (V 4)} (hd : Ev (‖D‖ ≤ 0.9))
    (l : Hy (Λ 4)) :
    Cost k a π D l (carrier k D l) (sep a π (carrier k D l)) := by
  have ha := h.a_pos
  have hk := h.k_pos
  let θ : Hy (V 4) := carrier k D l
  let s : Hy ℝ := 1 + a * ‖θ‖ + |π ⬝ᵥ θ|
  have eq : Ev (s = 1 + a * ‖θ‖ + |π ⬝ᵥ θ|) := .of_forall rfl
  have norm : Ev (‖θ‖ = |k| * ‖grid l - D‖) := .of_forall (norm_smul _ _)
  have hb := hd.mono (fun hd => lattice_bound hd l)
  have hs : Ev (1 ≤ s) := by aprice [ha, eq]
  have mid : k * (‖grid l‖ + ‖D‖) ≲ ‖θ‖ := by aprice [hb, norm]
  have mq : k * (‖grid l‖ + ‖D‖) ^ 2 ≲ s ^ 2 := by aprice [mid, h.wide, hk, ha, eq]
  have per : k * ‖grid l‖ ≲ s ^ 2 := by aprice [mq, hb]
  show Cost k a π D l θ s
  refine ⟨hs, by aprice [mq, per, hs], ?_, by aprice [mid], ?_⟩
  · have fl : Ev (0 < brk (freq l) ∧ brk (freq l) ≤
        1+ Fintype.card (Fin 4) * ((2*Real.pi)*‖grid l‖)) := by
      apply Ev.of_forall
      exact ⟨brk_pos _, by simpa [norm_freq, norm_grid] using brk_le (freq l)⟩
    aprice [ha, h.a_le, h.wide, hs, per, fl]
  · have dot : Ev (π ⬝ᵥ θ = k * (π ⬝ᵥ grid l - π ⬝ᵥ D)) :=
      .of_forall (by intro; simp only [θ, carrier, dotProduct_smul, dotProduct_sub, smul_eq_mul])
    have ax : k * (π ⬝ᵥ D) ≲ s^2 := by
      aprice [dp_cost π (grid l), hp, per, dot, ha, eq]
    aprice [mid, ax, ha, eq]

def target (k a B W : ℝ) (π D : V 4) (m N : ℕ) :=
  B * k ^ 4 * W / ((1 + k * ‖D‖) ^ m * (1 + k * a * ‖D‖ + k * |π ⬝ᵥ D|) ^ N)

lemma Cost.pay {D θ : Hy (V 4)} {l : Hy (Λ 4)} {s : Hy ℝ}
    (c : Cost k a π D l θ s) (h : CapScales k a) (B W : Hy ℝ) (m N j : ℕ) :
    k ^ 4 * (B * W / s ^ (12+2*N+2*j) / (1+‖θ‖) ^ m) ≲[b]
      target k a B W π D m N * sob (-6) l / (s ^ 2)^j := by
  simp only [sob_apply, target]
  have hp : Ev (0 < brk (freq l)) := .of_forall (brk_pos _)
  have h1 : (1 + k * a * ‖D‖ + k * |π ⬝ᵥ D|)^N ≲ (s^2)^N := by aprice [c.rapid]
  have h2 : (1 + k * ‖D‖)^m ≲ (1+‖θ‖)^m := by aprice [c.plain]
  aprice [hp, c.one, h1, h2, c.summable, h.a_pos, h.k_pos]

/-! ## Changing variables -/

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]

section
variable (k : ℝ) (A : E → V 4 → F) (L : E → Mat 4 4) (d : E → V 4) (l : Λ 4)

/-- Before changing variables. We will sample this on the lattice. -/
def signal (v : E) (y : V 4) :=
  cis ((τ) • y ⬝ᵥ d v) • A v ((τ) • y)

/-- The amplitude in moving frequency coordinates. -/
def profile (v : E) (z : V 4) :=
  A v (k • (L v *ᵥ z))

def changeMat (v : E) := (k / (τ)) • L v

def defect (v : E) :=
  k • (((L v)ᵀ *ᵥ d v - d 0) - ((L v)ᵀ *ᵥ grid l - grid l))

def rephased (v : E) (z : V 4) :=
  cis (defect k L d l v ⬝ᵥ z) • profile k A L v z

def jac (v : E) := (k / (τ)) ^ 4 * (L v).det

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma signal_sample (v) : vibrate (d v) (A v) = sample (signal A d) v := by
  simp only [vibrate, sample, signal, osc, freq_grid]

lemma tau_ne : (τ) ≠ 0 := by positivity

lemma signal_move (v z) :
    signal A d v (changeMat k L v *ᵥ z) =
      cis (k * (((L v)ᵀ *ᵥ d v) ⬝ᵥ z)) • profile k A L v z := by
  simp only [signal, changeMat, profile, smul_mulVec, smul_smul,
    mul_div_cancel₀ _ tau_ne, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm _ (d v), dotProduct_mulVec, mulVec_transpose]

lemma jac_det (v) : (changeMat k L v).det = jac k L v := by
  simp [changeMat, jac]

lemma jac_pos (hk : 0 < k) (v) (hd : 0 < (L v).det) : 0 < jac k L v := by
  unfold jac; positivity

end

omit [NormedSpace ℝ E] in
lemma signal_mode (hk : 0 < k) (v) (hd : 0 < (L v).det) :
    mode (freq l) (signal A d) v =
      jac k L v • mode (carrier k (d 0) l) (rephased k A L d l) v := by
  have hp := jac_pos k L hk v hd
  unfold mode ft
  have eq := subst (fun y => cis (-(freq l ⬝ᵥ y)) • signal A d v y)
    (M := changeMat k L v) (by rw [jac_det]; exact hp.ne') univ
  simp only [jac_det, abs_of_pos hp, preimage_univ, setIntegral_univ] at eq
  rw [eq]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [signal_move, rephased, smul_smul, smul_smul, ← cis_add, ← cis_add]
  congr 2
  rw [changeMat, smul_mulVec, freq_grid, smul_dotProduct, dotProduct_smul,
    smul_smul, mul_div_cancel₀ _ tau_ne, dotProduct_mulVec]
  simp only [carrier, defect, smul_dotProduct, sub_dotProduct, smul_eq_mul, mulVec_transpose]
  ring

lemma signal_cd (hk : 0 < k) (hL : ContDiffAt ℝ ∞ L 0) (h1 : 0 < (L 0).det)
    (hd : ContDiffAt ℝ ∞ (fun v => (L v)ᵀ *ᵥ d v - d 0) 0)
    (hp : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry (profile k A L)) (0, z))
    (y : V 4) :
    ContDiffAt ℝ ∞ (Function.uncurry (signal A d)) (0, y) := by
  let M := changeMat k L
  let z (p : E × V 4) := (M p.1)⁻¹ *ᵥ p.2
  have hM : ContDiffAt ℝ ∞ M 0 := hL.const_smul _
  have hdet : (M 0).det ≠ 0 := by rw [jac_det]; exact (jac_pos k L hk _ h1).ne'
  have hz : ContDiffAt ℝ ∞ z (0, y) :=
    ((mv.contDiff.contDiffAt.comp _ ((hM.matrix_inv hdet).comp (f := Prod.fst) (0, y) contDiffAt_fst))).clm_apply
      contDiffAt_snd
  have hv : ContDiffAt ℝ ∞ (fun v => (L v)ᵀ *ᵥ d v) 0 := by
    simpa using hd.add (contDiffAt_const (c := d 0))
  have hs : ContDiffAt ℝ ∞ (fun p => cis (k * (((L p.1)ᵀ *ᵥ d p.1) ⬝ᵥ z p)) •
      profile k A L p.1 (z p)) (0, y) := by
    refine ContDiffAt.smul (contDiff_cis.contDiffAt.comp (f := fun p =>
      k * (((L p.1)ᵀ *ᵥ d p.1) ⬝ᵥ z p)) _ (contDiffAt_const.mul ?_)) ?_
    · exact (dp.contDiff.contDiffAt.comp _ (hv.comp (f := Prod.fst) (0, y) contDiffAt_fst)).clm_apply hz
    exact (hp _).comp (f := fun p => (p.1, z p)) _ (contDiffAt_fst.prodMk hz)
  apply hs.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually
    (hM.matrix_det.continuousAt.eventually_ne hdet)] with p he
  dsimp only [Function.uncurry]
  rw [← signal_move]
  change _ = signal A d p.1 (M p.1 *ᵥ ((M p.1)⁻¹ *ᵥ p.2))
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he), one_mulVec]

def limited (C : ℝ) :=
  ∀ᶠ v in 𝓝 (0 : E), ∀ ξ, C * k < ‖ξ‖ → A v ξ = 0

omit [NormedSpace ℝ E] [NormedSpace ℂ F] in
lemma profile_off {C : ℝ} (hk : 0 < k) (h : limited k A C)
    (hL : ContinuousAt L 0) (h0 : L 0 = 1) :
    ∀ᶠ v in 𝓝 0, ∀ z, 2*|C| < ‖z‖ → profile k A L v z = 0 := by
  have small : ∀ᶠ v in 𝓝 0, ‖mv (1 - L v)‖ < 1 / 2 :=
    (mv.continuous.continuousAt.comp
      (continuousAt_const.sub hL)).norm.eventually (gt_mem_nhds (by simp [h0]))
  filter_upwards [h, small] with v hv hmv z hz
  refine hv _ ?_
  rw [norm_smul, Real.norm_of_nonneg hk.le, mul_comm C]
  apply mul_lt_mul_of_pos_left _ hk
  have bound : ‖z‖ - ‖L v *ᵥ z‖ ≤ (1/2)*‖z‖ :=
    (norm_sub_norm_le z _).trans (by
      rw [show z - L v *ᵥ z = (1 - L v) *ᵥ z by rw [sub_mulVec, one_mulVec]]
      exact ((mv _).le_opNorm z).trans (by gcongr))
  linarith [le_abs_self C]

lemma signal_pack {C R : ℝ} (hk : 0 < k) (h : limited k A C)
    (hL : ContDiffAt ℝ ∞ L 0) (h0 : L 0 = 1)
    (hd : ContDiffAt ℝ ∞ (fun v => (L v)ᵀ *ᵥ d v - d 0) 0)
    (hp : Pack R (profile k A L)) :
    Pack (C * k / (τ)) (signal A d) := by
  refine ⟨signal_cd _ _ _ _ hk hL (by simp [h0]) hd hp.cd, ?_⟩
  filter_upwards [h] with v hv y hy
  have b : C*k < ‖(τ) • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm (τ)]
    exact (div_lt_iff₀ (by positivity)).mp hy
  rw [signal, hv _ b, smul_zero]

end

/-! ## Jet of the rephased amplitude -/

variable {A : Hy (E → V 4 → F)} {L : Hy (E → Mat 4 4)} {d : Hy (E → V 4)}
  {l : Hy (Λ 4)} {s : Hy ℝ} {θ : Hy (V 4)}

lemma defect_zero (hd : Tight b k L d) (l : Hy (Λ 4)) :
    Ev (defect k L d l 0 = 0) :=
  hd.starts.mono fun he => by simp [defect, he]

/-- Here is where tightness matters. The defect vanishes and its jet
price is quadratic in the carrier mismatch. On that reduced parameter
scale the residual exponential costs essentially nothing. -/
lemma defect_jet (c : Cost k a π (d 0) l θ s) (h : CapScales k a) (hd : Tight b k L d) :
    CapJet b 1 (fun v => defect k L d l ((s^2)⁻¹ • v)) := by
  have jc : CapJet b ‖grid l‖ (fun _ : E => grid l) := JAt.const' _
  have jk : CapJet b |k| (fun _ : E => k) := JAt.const' _
  have j : CapJet b (s^2) (defect k L d l) :=
    (jk.smul (hd.residual.sub'
      (((hd.linear.map tp).bilinear mv jc).sub' jc))).mono
      (by aprice [c.change, h.k_pos])
  exact (shrink (by aprice [c.one]) j (defect_zero hd l)).mono (by aprice [])

lemma cap_comp {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {B : Hy ℝ} {f : Hy (E → G)} {g : Hy (G → H)}
    (hg : CapJet b B g) (hf : CapJet b 1 f) (e : Ev (f 0 = 0)) :
    CapJet b B (fun x => g (f x)) :=
  hf.comp_left (hg.congr_point (e.mono Eq.symm))

lemma jac_jet (hd : Tight b k L d) (hs : Ev (1 ≤ s)) :
    CapJet b (k^4) (fun v => jac k L ((s^2)⁻¹ • v)) := by
  have jd : CapJet b 1 (fun v => (L v).det) :=
    hd.linear.comp_left (JAt.of_compact (isCompact_singleton (x := (1 : Mat 4 4)))
      (fun _ _ => contDiff_det.contDiffAt) hd.starts)
  have jc : CapJet b (k^4) (fun _ : E => (k / (τ)) ^ 4) := JAt.const (by aprice [])
  have i : (s^2)⁻¹ ≲ 1 := by aprice [hs]
  have j : CapJet b 1 (fun v : E => (s^2)⁻¹ • v) := by jgrow [i]
  exact cap_comp ((jc.mul jd).mono (by ugrow [])) j (.of_forall (smul_zero _))

variable {R : ℝ} {B W : Hy ℝ} {g : Hy (V 4 → ℝ)} {t T : ℕ}

lemma bound_ball {z : Hy (V 4)} (hz : Ev (z ∈ ball R)) : ‖z‖ ≲ 1 := by
  simp only [mem_ball] at hz
  ugrow [hz]
lemma scale_lim (r : ℝ) : Tendsto (fun v : E => r • v) (𝓝 0) (𝓝 0) := by
  simpa using (show Tendsto id (𝓝 (0:E)) (𝓝 0) from tendsto_id).const_smul r

lemma rephased_amp (c : Cost k a π (d 0) l θ s) (h : CapScales k a)
    (hd : Tight b k L d) (p : Window R a g T W) (hp : ‖π‖ ≲ 1)
    (wg : ∀ z : Hy (V 4), ‖z‖ ≲ 1 → g z ≲ 1)
    (ha : Amp b R B π g t (profile k A L)) :
    Amp b R B π g t (fun v => rephased k A L d l ((s^2)⁻¹ • v)) := by
  have i : (s^2)⁻¹ ≲ 1 := by aprice [c.one]
  refine p.amp ?_ (fun z hz => ?_)
  · filter_upwards [ha.pack] with i h
    have hv := scale_lim (E := E) (s^2)⁻¹
    filter_upwards [hv.eventually h.support] with v ho z hz
    rw [rephased, ho _ hz, smul_zero]
  · have jy : CapJet b 1 (fun w : E × Test => z + slit π (g z) w.2) := by
      simp only [slit_apply]
      jgrow [hp, bound_ball hz, wg _ (bound_ball hz)]
    have jerr := cap_comp (defect_jet c h hd) (f := fun w : E × Test => w.1)
      (by jgrow []) (.of_forall rfl)
    have jc : CapJet b 1 cis :=
      JAt.of_compact (isCompact_singleton (x := (0:ℝ))) (fun _ _ => contDiff_cis.contDiffAt)
        (.of_forall rfl)
    have phase : CapJet b 1 (fun w : E × Test =>
        defect k L d l ((s^2)⁻¹ • w.1) ⬝ᵥ (z + slit π (g z) w.2)) :=
      (jerr.bilinear dp jy).mono (by ugrow [])
    have jph := cap_comp jc phase ((defect_zero hd l).mono (fun he => by simp [he]))
    have j := cap_comp (ha.jet z hz) (f := fun w : E × Test => ((s^2)⁻¹ • w.1, w.2))
      (by jgrow [i]) (by apply Ev.of_forall; intro; simp)
    exact (jph.bilinear (ContinuousLinearMap.lsmul ℝ ℂ) j).mono (by ugrow [])

/-- Toroidal cap kernel on a general packet window. -/
lemma toroidal [CompleteSpace F] (h : CapScales k a) (hd : Tight b k L d)
    (p : ∀ R : ℝ, 0 ≤ R → Window R a g T W) (hp : ‖π‖ ≲ 1)
    (wg : ∀ z : Hy (V 4), ‖z‖ ≲ 1 → g z ≲ 1)
    (hs : PackedFreq k A)
    (ha : ∀ z : Hy (V 4), ‖z‖ ≲ 1 →
      CapJet b (B / g z ^ t) (view π g z (profile k A L)))
    (m N : ℕ) (ht : t + m ≤ T) :
    CapJet b (target k a B W π (d 0) m N) (fun v => vibrate (d v) (A v)) := by
  obtain ⟨C, hs⟩ := hs
  have p := p (2*|C|) (by positivity)
  have amp : Amp b (2*|C|) B π g t (profile k A L) := by
    refine p.amp ?_ (fun z hz => ha _ (bound_ball hz))
    filter_upwards [h.k_pos, hs, hd.linear.sm, hd.starts] with i hk hs hL h1
    exact profile_off _ _ _ hk hs hL.continuousAt h1
  have pack : Ev (Pack (C * k / (τ)) (signal A d)) := by
    filter_upwards [h.k_pos, hs, hd.linear.sm, hd.starts, hd.residual.sm, amp.pack]
      with i hk hs hL h1 hd ha
    exact signal_pack _ _ _ _ hk hs hL h1 hd ha
  refine JAt.congr (f := sample (signal A d)) ?_
    (.of_forall <| Eventually.of_forall <| signal_sample A d)
  refine sample_jet pack fun l => ?_
  let θ : Hy (V 4) := carrier k (d 0) l
  let s : Hy ℝ := sep a π θ
  have c : Cost k a π (d 0) l θ s := costs h hp hd.small l
  -- Estimate this Fourier mode after rescaling parameter by 1/s².
  refine unshrink (r := s^2) (by aprice [c.one]) (pack.mono fun h => h.mode_cd _) (fun j => ?_)
  have jr := (rephased_amp c h hd p hp wg amp).estimate p θ (12+2*N+2*j) m ht
  refine (((jac_jet hd c.one).smul jr).mono (c.pay h B W m N j)).congr ?_
  filter_upwards [h.k_pos, hd.starts, hd.linear.sm] with i hk h0 hL
  have pos : ∀ᶠ v in 𝓝 0, 0 < (L v).det :=
    hL.matrix_det.continuousAt.eventually (lt_mem_nhds (by simp [h0]))
  filter_upwards [(scale_lim _).eventually pos] with v hv
  exact signal_mode _ _ _ _ _ hk _ hv

/-! ## Specializations -/

lemma plain [CompleteSpace F] (h : CapScales k a) (hd : Tight b k L d) (hs : PackedFreq k A)
    (ha : ∀ ξ : Hy (V 4), ‖ξ‖ ≲ k →
      CapJet b B (fun w : E × V 4 => A w.1 (L w.1 *ᵥ (ξ + (k * a) • w.2))))
    (N : ℕ) :
    CapJet b (B * k ^ 4 / (1 + k * a * ‖d 0‖) ^ N) (fun v => vibrate (d v) (A v)) := by
  have e : (target k a B 1 0 (d 0) 0 N : Hy ℝ) =
      (B * k ^ 4 / (1 + k * a * ‖d 0‖) ^ N : Hy ℝ) := by funext; simp [target]
  rw [← e]
  refine toroidal h hd (fun R _ => plain_window R h.a_pos) (by ugrow [])
    (fun _ _ => by aprice [h.a_pos, h.a_le]) hs ?_ _ _ (show 0+0 ≤ 0 by decide)
  intro z hz
  have j := cap_comp (ha (k • z) (by simp only [norm_smul]; ugrow [hz]))
    (f := fun w : E × Test => (w.1, w.2.2)) (by jgrow []) (.of_forall rfl)
  simp only [pow_zero, div_one]
  refine j.congr (.of_forall <| Eventually.of_forall fun w => ?_)
  simp [view, profile, slit_apply, ← mulVec_smul, smul_add, smul_smul]

lemma dp_lower (x : V 4) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Amp.maxCoord x
  calc
    _ ≤ |x i| ^ 2 := by gcongr
    _ = x i * x i := by rw [sq_abs, sq]
    _ ≤ _ := Finset.single_le_sum (f := fun j => x j * x j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma gap_cost (x π : Hy (V 4)) : axisGap x π ≲ ‖x‖ := by
  have h : Ev (|axisGap x π| ≤ ‖x‖ + |(x ⬝ᵥ π) / (π ⬝ᵥ π)| * ‖π‖) := by
    apply Ev.of_forall
    intro
    rw [axisGap, abs_norm, ← Real.norm_eq_abs, ← norm_smul]
    exact norm_sub_le ..
  have d : Ev (‖π‖ ^ 2 ≤ π ⬝ᵥ π) := .of_forall (dp_lower _)
  aprice [dp_cost x π, d, h]

lemma stationary (b : Budget) (k : Hy ℝ) (D : Hy (V 4)) (hd : Ev (‖D‖ ≤ 0.9)) :
    Tight b k (fun _ : ℝ => 1) (fun _ => D) := by
  refine ⟨hd, .of_forall rfl, by jgrow [], ?_⟩
  simp only [transpose_one, one_mulVec, sub_self]
  exact JAt.zero

lemma axial [CompleteSpace F] {A : Hy (V 4 → F)} {D : Hy (V 4)}
    (h : CapScales k a) (hd : Ev (‖D‖ ≤ 0.9)) (hp : ‖π‖ ≐ 1) (ht : t ≤ 3)
    (hs : ∃ C : ℝ, Ev (∀ ξ : V 4, C * k < ‖ξ‖ → A ξ = 0))
    (ha : ∀ ξ : Hy (V 4), ‖ξ‖ ≲ k →
      let g : Hy ℝ := a + axisGap (k⁻¹ • ξ) π
      CapJet b (B / g ^ t) (fun w : ℝ × V 4 => A (ξ + (k * w.1) • π + (k * g) • w.2)))
    (N : ℕ) :
    ‖vibrate D A‖ ≲[b] target k a B (Real.log (2+k)^3) π D (3-t) N := by
  have pk : PackedFreq k (fun _ : ℝ => A) :=
    hs.imp (fun _ h => h.mono fun h => Eventually.of_forall fun _ => h)
  have wg : ∀ z : Hy (V 4), ‖z‖ ≲ 1 → Axis.width a π z ≲ 1 := by
    intro z hz
    unfold Axis.width
    aprice [h.a_pos, h.a_le, gap_cost z π, hz]
  refine (toroidal h (stationary b k D hd) (fun R hR => axial_window R hR π h)
    hp.1 wg pk ?_ (3-t) N (t := t) (by omega)).val
  intro z hz
  have j := cap_comp (ha (k • z) (by simp only [norm_smul]; ugrow [hz]))
    (f := fun w : ℝ × Test => w.2) (by jgrow []) (.of_forall rfl)
  have e : Ev (a + axisGap (k⁻¹ • k • z) π = Axis.width a π z) :=
    h.k_pos.mono fun hk => by rw [inv_smul_smul₀ hk.ne']; rfl
  refine (j.mono ?_).congr ?_
  · have : Ev (B / (a + axisGap (k⁻¹ • k • z) π)^t = B / Axis.width a π z ^ t) :=
      e.mono fun e => by rw [e]
    ugrow [this]
  · filter_upwards [e] with i e
    exact Eventually.of_forall fun w => by
      rw [smul_smul] at e
      simp [view, profile, slit_apply, smul_add, smul_smul, e, add_assoc]

/-- Identify the real scalar instances for specialization. -/
abbrev canonical : NormedSpace ℝ F := inferInstance

lemma eq_canonical [r : NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] :
    r = canonical := by
  apply NormedSpace.ext
  funext t x
  exact (algebraMap_smul ℂ t x).symm

theorem stirAPI : StirAPI := by
  constructor
  · intro E F _ _ _ _ r _ ht
    cases eq_canonical (r := r)
    intro hfd b k a B A L d h hd hs ha N
    let := FiniteDimensional.complete ℝ F
    exact plain h hd hs ha N
  · intro F _ r _ ht
    cases eq_canonical (r := r)
    intro hfd b k a B A π d t h hd hp ht' hs ha N
    let := FiniteDimensional.complete ℝ F
    exact axial h hd hp ht' hs ha N

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Null.Caps.stirAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.Caps
