module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc.CapsHomOsc
public import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Symbol asymptotics for ray integrals

Scalar Euclidean part of ADS (exact symbol of
the short-range part, Abel limit for its principal symbol). Instead of
an explicit expansion by angular sectors we organize the same decay and
freezing argument using smoothness at a radial compactification.

* **Average**: general half-line integration by parts tool.
* **Radial**: smoothness on a radial blow-up and identification in
  regions of absolute convergence.
  In `front`, ρ is reciprocal radius, ζ is frequency after rescaling,
  and e² is damping. At ρ=0 we sample just the lag-zero density and for
  e≠0 we can do the lag integral, yielding the resolvent.
  To apply the tool we average over reparametrizations without changing
  the ray integral. Thus the velocity variable fills spacetime, and
  any nonzero ζ gives a nonzero linear phase.
* **Abel**: the Abel limit and its properties, even when the frequency
  is orthogonal to some velocities.
* **Radial** (second part): symbol estimates from homogeneity and smoothness.
-/

/-! ## Half-line tool

We show
smoothness of the parameter-dependent iterated integral
`∫_{t>0} ∫_v A(y+t z, v) exp(t R(v))` with:
* a smooth compactly supported profile `A`;
* parameters affecting `y, z` and the linear rate `R` smoothly;
* `Re R ≤ 0` on the velocities of interest, `R` not identically zero.

Exponential damping and transversal support are **not** required. Averaging
over velocities yields rapid decay in the lag variable `t`. Augment the
integral by a weight `(1+t)^{-n}`, justify smoothness by dominated estimates
for `n` large, then descend to `n=0` by an exact identity (integrate by parts
in velocity against a fixed linear phase).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
section
namespace Average

open _root_.Filter MeasureTheory _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

variable {P E F G : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {k : ℕ}

lemma slice {f : P × E → F} {p v} {n} (h : ContDiffAt ℝ n f (p, v)) :
    ContDiffAt ℝ n (fun q => f (q, v)) p :=
  h.comp p (contDiffAt_id.prodMk contDiffAt_const)

lemma jet_slice {f : P × E → F} {p v} (h : ContDiff ℝ k f) :
    jnorm k (fun q => f (q, v)) p ≤ jnorm k f (p, v) := by
  let L := ContinuousLinearMap.inl ℝ P E
  have hn : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun q => by
    change ‖(q, (0 : E))‖ ≤ _
    simp [Prod.norm_def]
  have hl (q) : L q + (0, v) = (q, v) := by
    ext <;> simp [L]
  have hd : ContDiff ℝ k (fun z => f (z + (0, v))) :=
    h.comp (contDiff_id.add contDiff_const)
  simpa only [max_eq_left hn, one_pow, one_mul, jnorm_comp_add_right, hl] using
    jnorm_comp_clm (y := p) L hd.contDiffAt

/-! ### Smoothness of parameter integrals from jet domination -/

lemma dominated [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure E} {s : Set E} {u : Set P} {w : E → ℝ}
    (hs : MeasurableSet s) (hu : IsOpen u) (hw : IntegrableOn w s μ)
    (f : P → E → F)
    (hf : ∀ p ∈ u, ∀ v ∈ s, ContDiffAt ℝ k (Function.uncurry f) (p, v))
    (hb : ∀ p ∈ u, ∀ v ∈ s, jnorm k (fun q => f q v) p ≤ w v) :
    (∀ p ∈ u, IntegrableOn (f p) s μ) ∧
    (∀ p ∈ u, ContDiffAt ℝ k (fun q => ∫ v in s, f q v ∂μ) p) := by
  induction k generalizing F
  all_goals
    have hm {p} (hp : p ∈ u) : AEStronglyMeasurable (f p) (μ.restrict s) :=
      ContinuousOn.aestronglyMeasurable (fun v hv =>
        ((hf p hp v hv).comp v (contDiffAt_const.prodMk contDiffAt_id))
          |>.continuousAt |>.continuousWithinAt) hs
    have hle {p} (hp : p ∈ u) : ∀ᵐ v ∂μ.restrict s, ‖f p v‖ ≤ w v :=
      (ae_restrict_mem hs).mono fun v hv =>
        (norm_le_jnorm _ (fun q => f q v) p).trans (hb p hp v hv)
    have hi : ∀ p ∈ u, IntegrableOn (f p) s μ :=
      fun _ hp => hw.mono' (hm hp) (hle hp)
    refine ⟨hi, fun p hp => ?_⟩
  case zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    refine ⟨u, hu.mem_nhds hp, fun q hq => ContinuousAt.continuousWithinAt ?_⟩
    refine continuousAt_of_dominated
      (eventually_mem_set.mpr (hu.mem_nhds hq) |>.mono fun _ => hm)
      (eventually_mem_set.mpr (hu.mem_nhds hq) |>.mono fun _ => hle) hw ?_
    exact (ae_restrict_mem hs).mono fun v hv =>
      (slice (hf q hq v hv)).continuousAt
  case succ k ih _ _ =>
    let d q v := fderiv ℝ (fun r => f r v) q
    have hd q (hq : q ∈ u) v (hv : v ∈ s) :
        ContDiffAt ℝ k (Function.uncurry d) (q, v) :=
      ContDiffAt.fderiv (f := fun z : P × E => fun r => f r z.2)
        ((hf q hq v hv).comp ((q, v), q) (f := fun z => (z.2, z.1.2))
          (contDiffAt_snd.prodMk contDiffAt_fst.snd))
        contDiffAt_fst (Nat.cast_succ k).ge
    have hbd q (hq : q ∈ u) v (hv : v ∈ s) :
        jnorm k (fun r => d r v) q ≤ w v :=
      jnorm_fderiv_le.trans (hb q hq v hv)
    obtain ⟨hid, hcd⟩ := ih d hd hbd
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨_, ⟨u, hu.mem_nhds hp, fun q hq => ?_⟩, hcd p hp⟩
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := d)
      (hu.mem_nhds hq)
      (eventually_mem_set.mpr (hu.mem_nhds hq) |>.mono fun _ => hm)
      (hi q hq) (hid q hq).aestronglyMeasurable ?_ hw ?_
    · exact (ae_restrict_mem hs).mono fun v hv r hr =>
        (norm_le_jnorm _ (fun r => d r v) r).trans (hbd r hr v hv)
    · exact (ae_restrict_mem hs).mono fun v hv r hr =>
        (slice (hf r hr v hv)).differentiableAt
          (by simp) |>.hasFDerivAt

/-! ### Uniform jets along growing rays -/

lemma compact_jet {K : Set P} (hK : IsCompact K) {f : P → E} (hf : ContDiff ℝ k f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p ∈ K, jnorm k f p ≤ C := by
  obtain ⟨c, hc⟩ := hK.bddAbove_image hf.continuous_jnorm.continuousOn
  exact ⟨max 1 c, le_max_left .., fun _ hp =>
    le_max_of_le_right (hc (mem_image_of_mem _ hp))⟩

/-- Jets bound for the exponentially damped profile on a half-plane. -/
lemma damped_jet {A : P → ℂ} (h : ContDiff ℝ k A) (hc : HasCompactSupport A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p (z : ℂ), z.re ≤ 0 →
      jnorm k (fun w : P × ℂ => Complex.exp w.2 * A w.1) (p, z) ≤ C := by
  let f := fun w : P × ℂ => Complex.exp w.2 * A w.1
  have hf : ContDiff ℝ k f := contDiff_snd.cexp.mul (h.comp contDiff_fst)
  obtain ⟨C, hc₁, hj⟩ := compact_jet (hc.prod (isCompact_singleton (x := (0 : ℂ)))) hf
  refine ⟨C, hc₁, fun p z hz => ?_⟩
  change jnorm k f (p, z) ≤ C
  by_cases hp : p ∈ tsupport A
  · let L := ContinuousLinearMap.mul ℝ ℂ (Complex.exp z)
    have hl : ‖L‖ ≤ 1 :=
      L.opNorm_le_bound zero_le_one fun c => by
        change ‖Complex.exp z * c‖ ≤ _
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hz) (norm_nonneg _)
    have he : (0, z) + (p, 0) = (p, z) := by simp
    have hf' : (fun w => f ((0, z) + w)) = fun w => L (f w) := by
      funext w
      change _ = Complex.exp z * f w
      simp only [f, Prod.snd_add, Prod.fst_add, zero_add, Complex.exp_add, mul_assoc]
    rw [← he, ← jnorm_comp_add_left, hf']
    exact (jnorm_clm_comp_of_le_one _ hf.contDiffAt hl).trans
      (hj _ ⟨hp, rfl⟩)
  · have he : f =ᶠ[𝓝 (p, z)] 0 := by
      filter_upwards [continuousAt_fst.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)] with w hw
      change Complex.exp w.2 * A w.1 = 0
      rw [show A w.1 = 0 from hw, mul_zero]
    rw [jnorm_congr he, jnorm_zero_fun]
    exact le_trans zero_le_one hc₁

/-- A smooth outer function with bounded jets, evaluated along varying rays,
has parameter jets bounded by a polynomial in the lag. -/
lemma ray_jet {K : Set P} (hK : IsCompact K) {a b : P → E} {g : E → F}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) (hg : ContDiff ℝ k g)
    {M : ℝ} (hM : 0 ≤ M)
    (hmg : ∀ p ∈ K, ∀ t : ℝ, 0 ≤ t → jnorm k g (a p + t • b p) ≤ M) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ p ∈ K,
      jnorm k (fun q => g (a q + t • b q)) p ≤ C * (1 + t) ^ k := by
  obtain ⟨A, hA, haK⟩ := compact_jet hK ha
  obtain ⟨B, _, hbK⟩ := compact_jet hK hb
  refine ⟨k.factorial * M * (max A B) ^ k, fun t ht p hp => ?_⟩
  have htB : ContDiff ℝ k (t • b) := contDiff_const.smul hb
  let f := a + t • b
  have hf : ContDiff ℝ k f := ha.add htB
  have hj : max 1 (jnorm k f p) ≤ max A B * (1 + t) := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_of_le_left hA)
      (le_add_of_nonneg_right ht)) ?_
    refine (jnorm_add ha.contDiffAt htB.contDiffAt).trans ?_
    rw [jnorm_const_smul _ hb.contDiffAt, Real.norm_of_nonneg ht,
      mul_add, mul_one, mul_comm (max A B)]
    exact add_le_add (le_max_of_le_left (haK p hp))
      (mul_le_mul_of_nonneg_left (le_max_of_le_right (hbK p hp)) ht)
  refine (jnorm_comp hg.contDiffAt hf.contDiffAt).trans ?_
  rw [mul_assoc ((k.factorial:ℝ) * M), ← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hmg p hp t ht) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (le_max_of_le_left zero_le_one) hj _)
    (pow_nonneg (le_max_of_le_left zero_le_one) _) (mul_nonneg (Nat.cast_nonneg _) hM)

/-! ### Smoothness with large added weight -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

set_option genSizeOf false in
set_option genInjectivity false in
structure Setup (P E V : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  y : P → E
  z : P → E
  R : P × V → ℂ
  hy : ContDiff ℝ ∞ y
  hz : ContDiff ℝ ∞ z
  hR : ContDiff ℝ ∞ R
  lin (p v t w) : R (p, v + t • w) = R (p, v) + (t : ℝ) • R (p, w)
  K : Set V
  hK : IsCompact K
  damp (p : P) : ∀ v ∈ K, (R (p, v)).re ≤ 0

namespace Setup

variable (s : Setup P E V)

def path (p : P) (t : ℝ) := s.y p + t • s.z p

def integrand (A : E × V → ℂ) (p : P) (t : ℝ) (v : V) :=
  Complex.exp (t • s.R (p, v)) * A (s.path p t, v)

structure Good (A : E × V → ℂ) : Prop where
  cd : ContDiff ℝ ∞ A
  cpt : HasCompactSupport A
  supp {q} : q ∈ tsupport A → q.2 ∈ s.K

variable {s} {A : E × V → ℂ}

lemma jets (h : s.Good A) (k : ℕ) {U : Set P} (hU : IsCompact U) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ p ∈ U, ∀ v ∈ s.K,
      jnorm k (fun q => s.integrand A q t v) p ≤ C * (1 + t) ^ k := by
  let g := fun w : (E × V) × ℂ => Complex.exp w.2 * A w.1
  let a := fun q : P × V => ((s.y q.1, q.2), (0 : ℂ))
  let b := fun q : P × V => ((s.z q.1, (0 : V)), s.R q)
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hg : ContDiff ℝ k g :=
    contDiff_snd.cexp.mul ((h.cd.of_le hk).comp contDiff_fst)
  have ha : ContDiff ℝ k a :=
    (((s.hy.of_le hk).comp contDiff_fst).prodMk contDiff_snd).prodMk contDiff_const
  have hb : ContDiff ℝ k b :=
    (((s.hz.of_le hk).comp contDiff_fst).prodMk contDiff_const).prodMk (s.hR.of_le hk)
  have he (t : ℝ) q :
      a q + t • b q = ((s.path q.1 t, q.2), t • s.R q) := by simp [a, b, path]
  obtain ⟨M, hM, hm⟩ := damped_jet (h.cd.of_le hk) h.cpt
  have hj q (hq : q ∈ U ×ˢ s.K) (t : ℝ) (ht : 0 ≤ t) :
      jnorm k g (a q + t • b q) ≤ M := by
    rw [he]
    refine hm _ _ ?_
    simpa only [Complex.real_smul, Complex.re_ofReal_mul] using
      mul_nonpos_of_nonneg_of_nonpos ht (s.damp q.1 q.2 hq.2)
  obtain ⟨C, hC⟩ := ray_jet (hU.prod s.hK) ha hb hg (zero_le_one.trans hM) hj
  refine ⟨C, fun t ht p hp v hv => ?_⟩
  have hd : ContDiff ℝ k (fun q => g (a q + t • b q)) :=
    hg.comp (ha.add ((contDiff_const (c := t)).smul hb))
  have := (jet_slice hd).trans (hC t ht (p, v) ⟨hp, hv⟩)
  simp only [he] at this
  exact this

lemma integrand_cd (h : s.Good A) :
    ContDiff ℝ ∞ (fun q : P × ℝ × V => s.integrand A q.1 q.2.1 q.2.2) :=
  (contDiff_snd.fst.smul (s.hR.comp (contDiff_fst.prodMk contDiff_snd.snd))).cexp.mul
    (h.cd.comp (((s.hy.comp contDiff_fst).add
      (contDiff_snd.fst.smul (s.hz.comp contDiff_fst))).prodMk contDiff_snd.snd))

lemma integrand_zero (h : s.Good A) {p : P} {t : ℝ} {v : V} (hv : v ∉ s.K) :
    s.integrand A p t v = 0 := by
  unfold integrand
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hq => hv (h.supp hq))

section
variable [MeasureSpace V]

def weight (n : ℕ) (t : ℝ) : ℝ :=
  ((1 + t) ^ n)⁻¹

def inner (s : Setup P E V) (A : E × V → ℂ) (p : P) (t : ℝ) : ℂ :=
  ∫ v, s.integrand A p t v

def lag (s : Setup P E V) (n : ℕ) (A : E × V → ℂ) (p : P) (t : ℝ) : ℂ :=
  weight n t • s.inner A p t

def total (s : Setup P E V) (n : ℕ) (A : E × V → ℂ) (p : P) : ℂ :=
  ∫ t in Ioi 0, s.lag n A p t

def Regular (s : Setup P E V) (k n : ℕ) (p : P) : Prop :=
  ∀ {A}, s.Good A →
    IntegrableOn (s.lag n A p) (Ioi 0) ∧ ContDiffAt ℝ k (s.total n A) p

variable [BorelSpace V] [FiniteDimensional ℝ V] [Measure.IsAddHaarMeasure (volume : Measure V)]

lemma regular_high [FiniteDimensional ℝ P] (s : Setup P E V) (k : ℕ) (p : P) :
    s.Regular k (k + 2) p := by
  intro A h
  obtain ⟨C, hC⟩ := jets h k (isCompact_closedBall p 1)
  have h2 : IntegrableOn (weight 2) (Ioi 0) := by
    refine (integrableOn_add_rpow_Ioi_of_lt (a := -2) (m := 1) (by norm_num)
      (by norm_num : -(1:ℝ) < 0)).congr_fun ?_ measurableSet_Ioi
    intro t ht
    have ht' : 0 ≤ t + 1 := (add_pos (mem_Ioi.mp ht) zero_lt_one).le
    show (t + 1) ^ (-2 : ℝ) = ((1 + t) ^ 2)⁻¹
    rw [Real.rpow_neg ht', Real.rpow_two, add_comm]
  have hw : IntegrableOn (fun tv => weight 2 tv.1 * C) (Ioi 0 ×ˢ s.K)
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact h2.mul_prod (integrableOn_const (hs := s.hK.measure_lt_top.ne))
  let f q (tv : ℝ × V) := weight (k+2) tv.1 • s.integrand A q tv.1 tv.2
  have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  refine And.elim ?_ (dominated (k := k) (u := Metric.ball p 1)
    (measurableSet_Ioi.prod s.hK.measurableSet) Metric.isOpen_ball hw f ?cd ?jet)
  case cd =>
    intro q _ tv htv
    exact ((((contDiffAt_const.add contDiffAt_snd.fst).pow (k+2)).inv
        (pow_ne_zero _ (add_pos zero_lt_one (mem_Ioi.mp htv.1)).ne')).smul
      (((integrand_cd h).of_le hk).contDiffAt))
  case jet =>
    rintro q hq ⟨t, v⟩ ⟨ht, hv⟩
    have h1t := add_pos zero_lt_one (mem_Ioi.mp ht)
    have hwn : 0 ≤ weight (k+2) t := inv_nonneg.mpr (pow_nonneg h1t.le _)
    have hc : ContDiffAt ℝ k (fun q => s.integrand A q t v) q :=
      slice (v := (t,v)) (((integrand_cd h).of_le hk).contDiffAt)
    change jnorm k (weight (k+2) t • fun q => s.integrand A q t v) q ≤ weight 2 t * C
    rw [jnorm_const_smul _ hc, Real.norm_of_nonneg hwn]
    refine (mul_le_mul_of_nonneg_left (hC t (mem_Ioi.mp ht).le q
      (Metric.ball_subset_closedBall hq) v hv) hwn).trans ?_
    unfold weight
    rw [pow_add, mul_inv_rev, mul_comm C, mul_assoc, inv_mul_cancel_left₀
      (pow_ne_zero _ h1t.ne')]
  intro hi hd
  have hqp := Metric.mem_ball_self (x := p) zero_lt_one
  simp only [IntegrableOn, ← Measure.prod_restrict] at hi hd
  have he q : s.lag (k+2) A q = (fun t => ∫ v in s.K, f q (t,v)) := by
    funext t
    simp only [lag, inner, f, integral_smul,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => integrand_zero h)]
  constructor
  · rw [he]
    exact (hi p hqp).integral_prod_left
  · refine (hd p hqp).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds p zero_lt_one] with q hq
    rw [total, he, integral_prod _ (hi q hq)]
end

/-! ### Removing the added weight by velocity integration by parts -/

def diff (A : E × V → ℂ) (w : V) (q : E × V) : ℂ :=
  fderiv ℝ A q (0, w)

lemma good_diff (h : s.Good A) (w : V) : s.Good (diff A w) where
  cd := (h.cd.fderiv_right (by simp)).clm_apply contDiff_const
  cpt := h.cpt.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ _)
  supp hq := h.supp (tsupport_fderiv_apply_subset ℝ _ hq)

lemma line_profile (h : s.Good A) (w : V) (y : E) (v : V) :
    HasLineDerivAt ℝ (fun u => A (y, u)) (diff A w (y, v)) v w := by
  have hr := ((h.cd.differentiable (by simp)) (y, v)).hasFDerivAt.hasLineDerivAt (0, w)
  unfold HasLineDerivAt at *
  simpa only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, diff] using hr

lemma line_exp (s : Setup P E V) (p : P) (t : ℝ) (w v : V) :
    HasLineDerivAt ℝ (fun u => Complex.exp (t • s.R (p, u)))
      ((t • s.R (p, w)) * Complex.exp (t • s.R (p, v))) v w := by
  unfold HasLineDerivAt
  simp only [s.lin]
  rw [mul_comm]
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const (s.R (p, w))).const_add (s.R (p, v))
    ).const_smul t).cexp

variable [MeasureSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [Measure.IsAddHaarMeasure (volume : Measure V)]

omit [FiniteDimensional ℝ V] in
lemma integrable_integrand (h : s.Good A) (p : P) (t : ℝ) :
    Integrable (s.integrand A p t) := by
  have hc : Continuous (s.integrand A p t) :=
    (integrand_cd h).continuous.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    s.hK (fun v hv => by_contra fun hn => hv (integrand_zero h hn)))

lemma inner_diff (h : s.Good A) (w : V) (p : P) (t : ℝ) :
    s.inner (diff A w) p t = -((t • s.R (p, w)) * s.inner A p t) := by
  let c := t • s.R (p, w)
  let f v := Complex.exp (t • s.R (p, v))
  let g v := A (s.path p t, v)
  have hcf : (fun v => (c * f v) * g v) = fun v => c * s.integrand A p t v :=
    funext fun v => mul_assoc c (f v) (g v)
  have hi : Integrable (fun v => (c * f v) * g v) := by
    rw [hcf]
    exact (integrable_integrand h p t).const_mul _
  have he : s.inner (diff A w) p t = -∫ v, (c * f v) * g v :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℂ)
      (f := f) (f' := fun v => c * f v)
      (g := g) (g' := fun v => diff A w (s.path p t, v)) (v := w)
      hi (integrable_integrand (good_diff h w) p t) (integrable_integrand h p t)
      (fun v _ => s.line_exp p t w v) (fun v _ => line_profile h w _ v)
  rw [he, hcf, integral_const_mul]
  rfl

lemma unweight (h : s.Good A) (n : ℕ) {w : V} {p : P} (hw : s.R (p, w) ≠ 0) :
    EqOn (s.lag n A p) (fun t =>
      s.lag (n+1) A p t - (s.R (p, w))⁻¹ * s.lag (n+1) (diff A w) p t) (Ioi 0) := by
  intro t ht
  simp only [lag]
  rw [inner_diff h]
  have he : weight n t = weight (n+1) t * (1+t) := by
    have ht' := (add_pos zero_lt_one (mem_Ioi.mp ht)).ne'
    unfold weight
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ ht', mul_one]
  rw [he]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
  have alg (x y c z : ℂ) (hy : y ≠ 0) :
      c * (1 + z) * x = c * x - y⁻¹ * (c * -(z * y * x)) := by
    field_simp; ring
  exact alg _ _ _ _ hw

lemma regular [FiniteDimensional ℝ P] (s : Setup P E V) (k : ℕ) (w : V)
    {n : ℕ} (hn : n ≤ k + 2) :
    ∀ p : P, s.R (p, w) ≠ 0 → s.Regular k n p := by
  induction hn using Nat.decreasingInduction with
  | self => exact fun p _ => s.regular_high k p
  | of_succ n _ ih =>
    intro p hp A h
    have hd := good_diff h w
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hR : ContDiffAt ℝ k (fun q => s.R (q, w)) p :=
      slice (s.hR.of_le hk).contDiffAt
    constructor
    · exact ((ih p hp h).1.sub ((ih p hp hd).1.const_mul _)).congr_fun
        (unweight h n hp).symm measurableSet_Ioi
    · refine ((ih p hp h).2.sub ((hR.inv hp).mul (ih p hp hd).2)).congr_of_eventuallyEq ?_
      filter_upwards [hR.continuousAt.eventually_ne hp] with q hq
      change s.total n A q = s.total (n+1) A q -
        (s.R (q, w))⁻¹ * s.total (n+1) (diff A w) q
      unfold total
      rw [setIntegral_congr_fun measurableSet_Ioi (unweight h n hq)]
      rw [integral_sub (ih q hq h).1 ((ih q hq hd).1.const_mul _), integral_const_mul]

end Setup

/-- Smoothness of velocity-averaged half-line integrals. Even where the joint
integral is only oscillatory, velocity is integrated first, giving a genuine
iterated integral. -/
theorem smooth
    [MeasureSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    [FiniteDimensional ℝ P]
    {y z : P → E} {R : P × V → ℂ} {A : E × V → ℂ}
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (hR : ContDiff ℝ ∞ R)
    (ha : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (hlin : ∀ p v t w, R (p, v + t • w) = R (p, v) + (t : ℝ) • R (p, w))
    (hdamp : ∀ p, ∀ q ∈ tsupport A, (R (p, q.2)).re ≤ 0)
    {p : P} {w : V} (hne : R (p, w) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => ∫ t : ℝ in Ioi 0, ∫ v,
      Complex.exp (t • R (q, v)) * A (y q + t • z q, v)) p := by
  let s : Setup P E V :=
    ⟨y, z, R, hy, hz, hR, hlin, Prod.snd '' tsupport A, hc.image continuous_snd, by
      rintro q _ ⟨u, hu, rfl⟩; exact hdamp q u hu⟩
  have h : s.Good A := ⟨ha, hc, fun hv => mem_image_of_mem _ hv⟩
  change ContDiffAt ℝ ∞ (fun q => ∫ t in Ioi 0, s.inner A q t) p
  have eqn : (fun q => ∫ t in Ioi 0, s.inner A q t) = s.total 0 A := by
    funext q
    simp only [Setup.total, Setup.lag, Setup.weight, pow_zero, inv_one, one_smul]
  rw [eqn]
  exact contDiffAt_infty.mpr fun k => (s.regular k w (Nat.zero_le _) p hne h).2

end Average
end

section

open _root_.Filter MeasureTheory _root_.Set
open scoped Topology _root_.ContDiff FastInstances FastInstances.Normed

/-! ## Making the radial face smooth -/

namespace Radial

def speedBump : ContDiffBump (3/2 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩

def χ : ℝ → ℝ := speedBump.normed volume

lemma χ_cd : ContDiff ℝ ∞ χ := speedBump.contDiff_normed

lemma speed_pos {s : ℝ} (h : s ∈ tsupport χ) : 0 < s := by
  rw [χ, ContDiffBump.tsupport_normed_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at h
  have hlo : -(1 / 2) ≤ s - 3/2 := h.1
  linarith only [hlo]

section Dilate
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma dilate (K : ℝ → F) (s : ℝ) :
    ∫ t in Ioi 0, (χ s * s) • K (s * t) =
      χ s • (∫ t in Ioi 0, K t) := by
  rw [integral_smul]
  by_cases h : χ s = 0
  · simp only [h, zero_mul, zero_smul]
  · have hs := speed_pos (subset_tsupport χ h)
    rw [integral_comp_mul_left_Ioi K 0 hs, mul_zero, mul_smul, smul_smul s,
      mul_inv_cancel₀ hs.ne', one_smul]

lemma average_dilate [CompleteSpace F] {K : ℝ → F} (hm : StronglyMeasurable K)
    (hi : IntegrableOn K (Ioi 0)) :
    (∫ t in Ioi 0, ∫ s, (χ s * s) • K (s * t)) = ∫ t in Ioi 0, K t := by
  suffices hf : Integrable (fun ts : ℝ × ℝ => (χ ts.2 * ts.2) • K (ts.2 * ts.1))
      ((volume.restrict (Ioi 0)).prod volume) by
    rw [integral_integral_swap hf]
    simp_rw [dilate]
    exact speedBump.integral_normed_smul volume _
  refine (integrable_prod_iff' ?_).mpr ⟨?_, ?_⟩
  · exact (((χ_cd.continuous.comp continuous_snd).mul continuous_snd).stronglyMeasurable.smul
      (hm.comp_measurable (measurable_snd.mul measurable_fst))).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    by_cases h : χ s = 0
    · simp only [h, zero_mul, zero_smul]; exact integrable_zero ..
    have hs := speed_pos (subset_tsupport χ h)
    refine Integrable.smul (χ s * s) (f := fun x => K (s * x)) ?_
    exact (integrableOn_Ioi_comp_mul_left_iff _ _ hs).mpr (by simpa only [mul_zero] using hi)
  · have hiχ : Integrable χ := speedBump.integrable_normed
    refine (hiχ.mul_const (∫ t in Ioi 0, ‖K t‖)).congr (Eventually.of_forall fun s => ?_)
    change χ s • _ = ∫ t in Ioi 0, ‖(χ s * s) • K (s * t)‖
    rw [← dilate (fun t => ‖K t‖)]
    have hn : 0 ≤ χ s * s := by
      by_cases h : χ s = 0
      · rw [h, zero_mul]
      exact mul_nonneg (speedBump.nonneg_normed ..) (speed_pos (subset_tsupport χ h)).le
    simp only [norm_smul, Real.norm_of_nonneg hn, smul_eq_mul]

end Dilate

abbrev Amp := V 4 × ℝ × V 3 → ℂ
abbrev Vel := ℝ × V 3
abbrev Bundle := (V 4 × ℝ) × Vel
abbrev Args := (V 4 × V 4) × ℝ
abbrev ArgsE := Args × ℝ

/-- Homogenize the velocities: replace u with v=(s,su) and t with t/s,
averaging over speeds s on a compact interval in (0,∞). -/
def profile (A : Amp) (q : Bundle) : ℂ :=
  let s := q.2.1
  (χ s * s * (s^3)⁻¹) • A (q.1.1, s * q.1.2, s⁻¹ • q.2.2)

variable {A : Amp}

lemma profile_zero {q : Bundle} (hs : χ q.2.1 = 0) : profile A q = 0 := by
  simp only [profile, hs, zero_mul, zero_smul]

lemma profile_cd (h : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (profile A) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  have hs : ContDiffAt ℝ ∞ (fun q => q.2.1) q := contDiffAt_snd.fst
  by_cases hq : q.2.1 ∈ tsupport χ
  · have hn := (speed_pos hq).ne'
    have hf := ((χ_cd.comp_contDiffAt q hs).mul hs).mul
      ((hs.pow 3).inv (pow_ne_zero _ hn))
    refine hf.smul ?_
    exact h.comp_contDiffAt q (contDiffAt_fst.fst.prodMk
      ((hs.mul contDiffAt_fst.snd).prodMk ((hs.inv hn).smul contDiffAt_snd.snd)))
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact (hs.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp hq)).mono
      (fun _ hq => profile_zero hq)

lemma profile_cpt (h : HasCompactSupport A) : HasCompactSupport (profile A) := by
  let L : ℝ × (V 4 × ℝ × V 3) → Bundle := fun (s, x, t, u) =>
    ((x, s⁻¹ * t), s, s • u)
  have hl : ContinuousOn L (tsupport χ ×ˢ tsupport A) := by
    intro p hp
    exact ((continuousAt_snd.fst.prodMk
      ((continuousAt_fst.inv₀ (speed_pos hp.1).ne').mul continuousAt_snd.snd.fst)
        ).prodMk (continuousAt_fst.prodMk
          (continuousAt_fst.smul continuousAt_snd.snd.snd))).continuousWithinAt
  have hcχ : IsCompact (tsupport χ) := speedBump.hasCompactSupport_normed
  refine HasCompactSupport.of_support_subset_isCompact ((hcχ.prod h).image_of_continuousOn hl) ?_
  rintro ⟨⟨x,t⟩, s, v⟩ hq
  have hs : s ∈ tsupport χ :=
    subset_tsupport χ (show χ s ≠ 0 from fun he => hq (profile_zero he))
  have hn := (speed_pos hs).ne'
  have hA : (x, s * t, s⁻¹ • v) ∈ tsupport A :=
    subset_tsupport A (show A _ ≠ 0 from fun he => hq (by simp only [profile, he, smul_zero]))
  exact ⟨(s, x, s * t, s⁻¹ • v), ⟨hs, hA⟩,
    by simp only [L, inv_mul_cancel_left₀ hn, smul_inv_smul₀ hn]⟩

lemma profile_speed {q : Bundle} (hq : q ∈ tsupport (profile A)) : 0 < q.2.1 := by
  have : tsupport (profile A) ⊆ (fun q => q.2.1) ⁻¹' tsupport χ :=
    closure_minimal
      (fun _ h => subset_tsupport χ (fun he => h (profile_zero he)))
      ((isClosed_tsupport _).preimage continuous_snd.fst)
  exact speed_pos (this hq)

/-- Negative exponential rate. -/
def rate (ζ : V 4) (e : ℝ) (v : Vel) : ℂ :=
  -((e^2 * v.1 : ℝ) + Complex.I * (ζ ⬝ᵥ vecT v.1 v.2 : ℝ))

def vecL : Vel →ₗ[ℝ] V 4 where
  toFun v := vecT v.1 v.2
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma phase_cd {f : P → V 4} {g : P → Vel}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => (↑(f p ⬝ᵥ vecT (g p).1 (g p).2 : ℝ) : ℂ)) := by
  have hg' : ContDiff ℝ ∞ (fun p => vecT (g p).1 (g p).2) :=
    vecL.toContinuousLinearMap.contDiff.comp hg
  have h : ContDiff ℝ ∞ (fun p => f p ⬝ᵥ vecT (g p).1 (g p).2) := by
    unfold dotProduct
    exact ContDiff.sum (fun i _ => (contDiff_pi.mp hf i).mul (contDiff_pi.mp hg' i))
  exact Complex.ofRealCLM.contDiff.comp h

lemma rate_cd {f : P → V 4} {g : P → Vel} {e : P → ℝ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun p => rate (f p) (e p) (g p)) :=
  ((Complex.ofRealCLM.contDiff.comp ((he.pow 2).mul hg.fst)).add
    (contDiff_const.mul (phase_cd hf hg))).neg

end

lemma rate_real (ζ : V 4) (e : ℝ) (v : Vel) :
    (rate ζ e v).re = -(e^2 * v.1) := by simp [rate, sq]

noncomputable def rateL (ζ : V 4) (e : ℝ) : Vel →ₗ[ℝ] ℂ where
  toFun := rate ζ e
  map_add' v w := by
    simp only [rate]
    have he := map_add vecL v w
    change vecT (v+w).1 (v+w).2 = vecT v.1 v.2 + vecT w.1 w.2 at he
    rw [he, Prod.fst_add, dotProduct_add, mul_add, Complex.ofReal_add, Complex.ofReal_add,
      mul_add]
    abel
  map_smul' t v := by
    change rate ζ e (t • v) = t • rate ζ e v
    have he := vecL.map_smul t v
    change vecT (t • v).1 (t • v).2 = t • vecT v.1 v.2 at he
    rw [rate, rate, he, Prod.smul_fst, dotProduct_smul]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring

lemma rate_detect {ζ : V 4} (hζ : ζ ≠ 0) (e : ℝ) : ∃ v, rate ζ e v ≠ 0 := by
  by_contra! h
  apply hζ
  funext i
  let q : V 4 := Pi.single i 1
  have hi := congrArg Complex.im (h (q 0, space q))
  rw [rate, vecT_space] at hi
  dsimp only [q] at hi
  rw [dotProduct_single, mul_one, Complex.neg_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im] at hi
  simpa using hi

def lifted (A : Amp) (x ζ : V 4) (ρ e t : ℝ) (v : Vel) : ℂ :=
  Complex.exp (t • rate ζ e v) * profile A ((x, ρ*t), v)

/-- Resolved radial symbol, including damping parameter e. -/
def front (A : Amp) (p : ArgsE) : ℂ :=
  ∫ t in Ioi 0, ∫ v, lifted A p.1.1.1 p.1.1.2 p.1.2 p.2 t v

lemma front_cd' (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    {p : ArgsE} (hp : p.1.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (front A) p := by
  let R := fun q : ArgsE × Vel => rate q.1.1.1.2 q.1.2 q.2
  let y := fun q : ArgsE => (q.1.1.1, (0 : ℝ))
  let z := fun q : ArgsE => ((0 : V 4), q.1.2)
  have hR : ContDiff ℝ ∞ R := rate_cd contDiff_fst.fst.fst.snd contDiff_fst.snd contDiff_snd
  obtain ⟨w, hw⟩ := rate_detect hp p.2
  have eqn : front A = fun q => ∫ t : ℝ in Ioi 0, ∫ v,
      Complex.exp (t • R (q, v)) * profile A (y q + t • z q, v) := by
    have he (q : ArgsE) (t : ℝ) : y q + t • z q = (q.1.1.1, q.1.2 * t) := by
      simp [y, z, mul_comm]
    simp_rw [he]
    rfl
  rw [eqn]
  have : Measure.IsAddHaarMeasure (volume : Measure Vel) :=
    inferInstanceAs (Measure.IsAddHaarMeasure (volume.prod volume : Measure Vel))
  refine Average.smooth (w := w)
    (contDiff_fst.fst.fst.prodMk contDiff_const) (contDiff_const.prodMk contDiff_fst.snd)
    hR (profile_cd h) (profile_cpt hc) ?_ ?_ hw
  · intro q v t u
    let L := rateL q.1.1.2 q.2
    change L _ = L _ + t • L _
    rw [map_add, map_smul]
  · intro q b hb
    change (rate _ _ _).re ≤ 0
    rw [rate_real]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (profile_speed hb).le)

lemma front_cd (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    {p : ArgsE} (hp : p.1.2 ≠ 0 ∨ p.1.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (front A) p := by
  -- One can always add ρ to the temporal frequency by modulating A.
  by_cases hz : p.1.1.2 = 0
  · have hr := hp.resolve_right (not_not_intro hz)
    let b : V 4 := Pi.single 0 1
    let sh : ArgsE → ArgsE := fun q => (((q.1.1.1, q.1.1.2 + q.1.2 • b), q.1.2), q.2)
    let B : Amp := fun r => Complex.exp (Complex.I * r.2.1) * A r
    have hs : ContDiff ℝ ∞ sh :=
      ((contDiff_fst.fst.fst.prodMk (contDiff_fst.fst.snd.add
        (contDiff_fst.snd.smul contDiff_const))).prodMk contDiff_fst.snd).prodMk contDiff_snd
    have hb : ContDiff ℝ ∞ B :=
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd.fst)).cexp.mul h
    have hbc : HasCompactSupport B := hc.mul_left
    have hs' : (sh p).1.1.2 ≠ 0 := by
      change p.1.1.2 + _ ≠ 0
      rw [hz, zero_add]
      have : b ≠ 0 := fun he => one_ne_zero (α := ℝ) (by simpa [b] using congrFun he 0)
      exact smul_ne_zero hr this
    suffices eqn : front B ∘ sh = front A by
      rw [← eqn]
      exact (front_cd' hb hbc hs').comp p hs.contDiffAt
    funext ⟨⟨⟨x, ζ⟩, ρ⟩, e⟩
    simp only [front, sh, Function.comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have halg : t • rate (ζ + ρ • b) e v + Complex.I * (v.1 * (ρ * t) : ℝ) =
        t • rate ζ e v := by
      unfold rate b
      rw [add_dotProduct, smul_dotProduct, single_dotProduct, vecT_zero, one_mul]
      simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    simp only [lifted, profile, B]
    rw [← mul_smul_comm, ← mul_assoc, ← Complex.exp_add, halg]
  · exact front_cd' h hc hz

def raw (A : Amp) (x ζ : V 4) (ρ e t : ℝ) (u : V 3) : ℂ :=
  Complex.exp (t • rate ζ e (1, u)) * A (x, ρ*t, u)

lemma raw_cont (h : ContDiff ℝ ∞ A) (x ζ : V 4) (ρ e : ℝ) :
    Continuous (Function.uncurry (raw A x ζ ρ e)) := by
  have hr : ContDiff ℝ ∞ (fun p : ℝ × V 3 => rate ζ e (1, p.2)) :=
    rate_cd contDiff_const contDiff_const (contDiff_const.prodMk contDiff_snd)
  exact ((contDiff_fst.smul hr).cexp.mul
    (h.comp (contDiff_const.prodMk
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)))).continuous

lemma integrate_space (x ζ : V 4) (ρ e t s : ℝ) :
    (∫ v, lifted A x ζ ρ e t (s, v)) =
      (χ s * s) • ∫ u, raw A x ζ ρ e (s*t) u := by
  by_cases h : χ s = 0
  · simp only [lifted, profile_zero (q := (_, (s, _))) h, mul_zero, integral_zero,
      h, zero_mul, zero_smul]
  have hs := speed_pos (subset_tsupport χ h)
  have he u : lifted A x ζ ρ e t (s, s • u) =
      (χ s * s * (s^3)⁻¹) • raw A x ζ ρ e (s*t) u := by
    have hl : rate ζ e (s, s • u) = s • rate ζ e (1, u) := by
      have : (s, s • u) = s • ((1, u) : Vel) := by simp
      rw [this]
      exact (rateL ζ e).map_smul s (1, u)
    simp only [lifted, profile, raw, inv_smul_smul₀ hs.ne']
    rw [hl, smul_smul, mul_comm t s, mul_left_comm s ρ, mul_smul_comm]
  have hs3 : (s^3)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hs.ne')
  have hint := volume.integral_comp_smul_of_nonneg
    (fun v => lifted A x ζ ρ e t (s, v)) s (hR := hs.le)
  have h3 : Module.finrank ℝ (V 3) = 3 := by simp
  simp_rw [h3, he] at hint
  apply smul_right_injective _ hs3
  dsimp only
  rw [← hint, integral_smul, smul_smul, mul_comm _ ((s^3)⁻¹)]

lemma slice_cpt {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Zero Z] {f : X × Y → Z} (hf : HasCompactSupport f) (x : X) :
    HasCompactSupport (fun y => f (x, y)) :=
  HasCompactSupport.of_support_subset_isCompact (hf.image continuous_snd)
    fun y hy => ⟨(x, y), subset_tsupport f hy, rfl⟩

lemma front_raw (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    {x ζ : V 4} {ρ e : ℝ}
    (hi : Integrable (Function.uncurry (raw A x ζ ρ e))
      ((volume.restrict (Ioi 0)).prod volume)) :
    front A (((x,ζ),ρ),e) = ∫ t in Ioi 0, ∫ u, raw A x ζ ρ e t u := by
  have hm := (raw_cont h x ζ ρ e).stronglyMeasurable.integral_prod_right' (ν := volume)
  have int : IntegrableOn (fun t => ∫ u, raw A x ζ ρ e t u) (Ioi 0) :=
    hi.integral_prod_left
  dsimp only [Function.uncurry] at hm
  rw [← average_dilate hm int]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hl : Continuous (lifted A x ζ ρ e t) :=
    ((continuous_const.smul (rateL ζ e).continuous_of_finiteDimensional).cexp).mul
      ((profile_cd h).continuous.comp (continuous_const.prodMk continuous_id))
  have ih : Integrable (lifted A x ζ ρ e t) (volume.prod volume) :=
    hl.integrable_of_hasCompactSupport (slice_cpt (profile_cpt hc) (x, ρ*t)).mul_left
  simpa only [integrate_space] using! integral_prod _ ih

lemma front_scale (A : Amp) (x ζ : V 4) (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    front A (((x,ζ),ρ),0) = r • front A (((x,r • ζ),r*ρ),0) := by
  have he (t : ℝ) (v : Vel) :
      lifted A x (r • ζ) (r*ρ) 0 t v = lifted A x ζ ρ 0 (r*t) v := by
    have hrate : rate (r • ζ) 0 v = r • rate ζ 0 v := by
      simp only [rate, smul_dotProduct, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_mul, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero]
      ring
    unfold lifted
    rw [hrate, smul_smul, mul_comm t r, mul_comm r ρ, mul_assoc]
  unfold front
  dsimp only
  simp_rw [he]
  rw [integral_comp_mul_left_Ioi (fun t => ∫ v, lifted A x ζ ρ 0 t v) 0 hr,
      mul_zero, smul_inv_smul₀ hr.ne']

lemma exact_front (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A) (x ξ : V 4) :
    chartSymbol A (x, ξ) = front A (((x,adjust ξ),1),0) := by
  rw [front_raw h hc]
  · have phase (u : V 3) : adjust ξ ⬝ᵥ vecT 1 u = ξ ⬝ᵥ vecT 8⁻¹ u := by
      simp only [adjust, dotProduct, Fin.sum_univ_succ, vecT_zero, vecT_succ,
        space, mul_one, mul_comm (8⁻¹ : ℝ)]
    have rate_eq (t : ℝ) (u : V 3) : t • rate (adjust ξ) 0 (1, u) =
        -Complex.I * (t * (ξ ⬝ᵥ vecT 8⁻¹ u) : ℝ) := by
      simp only [rate, phase, zero_pow (by decide : 2 ≠ 0), zero_mul,
        Complex.ofReal_zero, zero_add, Complex.ofReal_mul, Complex.real_smul]
      ring
    simp only [raw, chartSymbol, rate_eq, one_mul]
  · have hcpt : HasCompactSupport (Function.uncurry (raw A x (adjust ξ) 1 0)) := by
      unfold Function.uncurry raw
      simp only [one_mul]
      exact (slice_cpt hc x).mul_left
    exact (raw_cont h ..).integrable_of_hasCompactSupport hcpt

lemma resolvent_front (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (x ζ : V 4) {e : ℝ} (he : e ≠ 0) :
    resolvent (fun u => A (x,0,u)) ζ (e^2) = front A (((x,ζ),0),e) := by
  let b u := A (x,0,u)
  have hb : Integrable b :=
    (h.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      ).integrable_of_hasCompactSupport (slice_cpt (slice_cpt hc x) 0)
  have he2 := sq_pos_of_ne_zero he
  have hre (u : V 3) : (rate ζ e (1,u)).re = -(e^2) := by simp [rate_real]
  have hi : Integrable (Function.uncurry (raw A x ζ 0 e))
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos he2) 0).mul_prod hb.norm).mono'
      (raw_cont h ..).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ⟨t,u⟩ => le_of_eq ?_
    change ‖raw A x ζ 0 e t u‖ = Real.exp (-(e^2)*t) * ‖b u‖
    rw [raw, norm_mul, zero_mul, Complex.norm_exp, Complex.real_smul,
      Complex.re_ofReal_mul, hre, mul_comm t]
  rw [front_raw h hc hi, integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hneg : (rate ζ e (1,u)).re < 0 := by rw [hre]; exact neg_neg_of_pos he2
  have heq (t : ℝ) : raw A x ζ 0 e t u =
      Complex.exp (rate ζ e (1,u) * t) * b u := by
    rw [raw, zero_mul, Complex.real_smul, mul_comm (t : ℂ)]
  simp only [heq]
  rw [integral_mul_const, integral_exp_mul_complex_Ioi hneg,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, rate]
  rw [mul_one, neg_div_neg_eq, one_div, div_eq_mul_inv, mul_comm _ (b u)]

lemma tendsto_front (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (x : V 4) {ζ : V 4} (hζ : ζ ≠ 0) :
    Tendsto (resolvent (fun u => A (x,0,u)) ζ) (𝓝[>] 0)
      (𝓝 (front A (((x,ζ),0),0))) := by
  have hs : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hd := front_cd h hc (p := (((x, ζ),0),0)) (Or.inr hζ)
  refine (hd.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hs)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have he := resolvent_front h hc x ζ (Real.sqrt_pos.mpr (mem_Ioi.mp hδ)).ne'
  rw [Real.sq_sqrt (mem_Ioi.mp hδ).le] at he
  exact he.symm

lemma abel_front (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)
    (x : V 4) {ζ : V 4} (hζ : ζ ≠ 0) :
    abel (fun u => A (x,0,u)) ζ = front A (((x,ζ),0),0) :=
  (tendsto_front h hc x hζ).limUnder_eq

end Radial

/-! ## Abel transform -/

namespace Abel

open Radial

lemma localize {B : V 4 × V 3 → ℂ} {s : Set (V 4)}
    (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B (s ×ˢ univ))
    {k : Set (V 3)} (hk : IsCompact k)
    (hsupp : ∀ x ∈ s, Function.support (fun u => B (x, u)) ⊆ k)
    {x : V 4} (hx : x ∈ s) :
    ∃ A : Amp, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧
      ∀ᶠ y in 𝓝 x, (fun u => B (y, u)) = (fun u => A (y, 0, u)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((continuous_fst.tendsto (x, (0 : ℝ))) (hs.mem_nhds hx))
  let f : ContDiffBump (x, (0 : ℝ)) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have hf : tsupport ↑f ⊆ Prod.fst ⁻¹' s := by
    rw [f.tsupport_eq]
    exact hsub
  let g := fun p : V 4 × ℝ × V 3 => (p.1, p.2.1)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk contDiff_snd.fst
  refine ⟨fun p => f (g p) • B (p.1, p.2.2), contDiff_iff_contDiffAt.mpr (fun p => ?_), ?_, ?_⟩
  · by_cases hp : g p ∈ tsupport ↑f
    · refine (f.contDiff.comp hg).contDiffAt.smul ?_
      have hd := hB.contDiffAt ((hs.prod isOpen_univ).mem_nhds
        (x := (p.1, p.2.2)) ⟨hf hp, mem_univ _⟩)
      exact hd.comp p (contDiffAt_fst.prodMk contDiffAt_snd.snd)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hg.continuous.tendsto p).eventually
        (notMem_tsupport_iff_eventuallyEq.mp hp)] with q hq
      rw [show f (g q) = 0 from hq, zero_smul]
  · refine HasCompactSupport.of_support_subset_isCompact
      ((f.hasCompactSupport.prod hk).image (Homeomorph.prodAssoc _ _ _).continuous) ?_
    intro p hp
    change f (g p) • B (p.1, p.2.2) ≠ 0 at hp
    have hfp : g p ∈ tsupport ↑f :=
      subset_tsupport _ (show f (g p) ≠ 0 from fun h => hp (by rw [h, zero_smul]))
    have hbp : B (p.1, p.2.2) ≠ 0 := fun h => hp (by rw [h, smul_zero])
    exact ⟨(g p, p.2.2), ⟨hfp, hsupp p.1 (hf hfp) hbp⟩, rfl⟩
  · filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually
      f.eventuallyEq_one] with y hy
    funext u
    change B (y, u) = f (y, 0) • _
    rw [show f (y, 0) = 1 from hy, one_smul]

lemma smooth {B : V 4 × V 3 → ℂ} {s : Set (V 4)}
    (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ B (s ×ˢ univ))
    {k : Set (V 3)} (hk : IsCompact k)
    (hsupp : ∀ x ∈ s, Function.support (fun u => B (x, u)) ⊆ k)
    {x ζ : V 4} (hx : x ∈ s) (hζ : ζ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : V 4 × V 4 => abel (fun u => B (z.1, u)) z.2) (x, ζ) := by
  obtain ⟨A, ha, hc, he⟩ := localize hs hB hk hsupp hx
  have hd := front_cd ha hc (p := (((x, ζ),0),0)) (Or.inr hζ)
  refine (hd.comp (x, ζ)
    ((contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const)
    ).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually he, continuousAt_snd.eventually_ne hζ] with y hy hz
  rw [hy]
  exact abel_front ha hc y.1 hz

variable {B C : V 3 → ℂ} {ζ : V 4}

lemma profile_exists (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) :
    ∃ A : Amp, ContDiff ℝ ∞ A ∧ HasCompactSupport A ∧ B = (fun u => A (0, 0, u)) := by
  obtain ⟨A, ha, hc, he⟩ := localize isOpen_univ (hB.comp contDiff_snd).contDiffOn hcB
    (fun _ _ => subset_tsupport B) (mem_univ 0)
  exact ⟨A, ha, hc, he.self_of_nhds⟩

lemma tendsto (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    Tendsto (resolvent B ζ) (𝓝[>] 0) (𝓝 (abel B ζ)) := by
  obtain ⟨A, ha, hc, rfl⟩ := profile_exists hB hcB
  rw [abel_front ha hc 0 hζ]
  exact tendsto_front ha hc 0 hζ

lemma scale (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    abel B (r • ζ) = r⁻¹ • abel B ζ := by
  obtain ⟨A, ha, hc, rfl⟩ := profile_exists hB hcB
  rw [abel_front ha hc 0 (smul_ne_zero hr.ne' hζ), abel_front ha hc 0 hζ,
    front_scale A 0 ζ 0 hr, mul_zero, inv_smul_smul₀ hr.ne']

def phase (ζ : V 4) (u : V 3) : ℂ :=
  Complex.I * (ζ ⬝ᵥ vecT 1 u : ℝ)

lemma phase_cts (ζ : V 4) : Continuous (phase ζ) :=
  continuous_const.mul (phase_cd contDiff_const (contDiff_const.prodMk contDiff_id)).continuous

def dens (B : V 3 → ℂ) (ζ : V 4) (δ : ℝ) (u : V 3) : ℂ :=
  B u / (δ + phase ζ u)

lemma denom_ne (ζ : V 4) {δ : ℝ} (hδ : 0 < δ) (u) : (δ : ℂ) + phase ζ u ≠ 0 := by
  intro h
  exact hδ.ne' (by simpa [phase] using congrArg Complex.re h)

lemma dens_int (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B)
    (ζ : V 4) {δ : ℝ} (hδ : 0 < δ) : Integrable (dens B ζ δ) := by
  have hc : Continuous (dens B ζ δ) :=
    hB.continuous.div (continuous_const.add (phase_cts ζ)) (denom_ne ζ hδ)
  apply hc.integrable_of_hasCompactSupport
  unfold dens
  simp only [div_eq_mul_inv]
  exact hcB.mul_right

lemma away (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (_hζ : ζ ≠ 0)
    (hne : ∀ u ∈ tsupport B, ζ ⬝ᵥ vecT 1 u ≠ 0) :
    abel B ζ = resolvent B ζ 0 := by
  suffices hc : Continuous (resolvent B ζ) from
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).limUnder_eq
  have hd : Continuous (Function.uncurry (dens B ζ)) := by
    refine continuous_iff_continuousAt.mpr ?_
    rintro ⟨δ,u⟩
    by_cases hu : u ∈ tsupport B
    · have hn : (δ : ℂ) + phase ζ u ≠ 0 := by
        intro h
        exact hne u hu (by simpa [phase] using congrArg Complex.im h)
      exact (hB.continuous.comp continuous_snd).continuousAt.div
        ((Complex.continuous_ofReal.comp continuous_fst).add
          ((phase_cts ζ).comp continuous_snd)).continuousAt hn
    · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [continuousAt_snd.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hu)] with z hz
      change 0 = B z.2 / _
      rw [show B z.2 = 0 from hz, zero_div]
  refine (continuous_parametric_integral_of_continuous (μ := volume) hd hcB).congr (fun δ => ?_)
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu =>
    by rw [dens, image_eq_zero_of_notMem_tsupport hu, zero_div])

lemma phase_eq (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    abel (fun u => phase ζ u * B u) ζ = ∫ u, B u := by
  have hδ : Tendsto (fun δ : ℝ => (δ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := ∫ u, B u)).sub (hδ.mul (tendsto hB hcB hζ))
  rw [zero_mul, sub_zero] at ht
  refine (ht.congr' ?_).limUnder_eq
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hi := (dens_int hB hcB ζ (mem_Ioi.mp hδ)).const_mul (δ : ℂ)
  change (∫ u, B u) - (δ : ℂ) * (∫ u, dens B ζ δ u) = _
  rw [← integral_const_mul,
    ← integral_sub (hB.continuous.integrable_of_hasCompactSupport hcB) hi]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change B u - _ * dens B ζ δ u = phase ζ u * B u / (δ + phase ζ u)
  rw [dens, ← mul_div_assoc, sub_div' (denom_ne ζ (mem_Ioi.mp hδ) u)]
  ring

lemma zero (ζ : V 4) : abel (fun _ => 0) ζ = 0 := by
  unfold abel resolvent
  simp only [zero_div, integral_zero]
  exact tendsto_const_nhds.limUnder_eq

lemma add (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B)
    (hC : ContDiff ℝ ∞ C) (hcC : HasCompactSupport C) (hζ : ζ ≠ 0) :
    abel (fun u => B u + C u) ζ = abel B ζ + abel C ζ := by
  refine (((tendsto hB hcB hζ).add (tendsto hC hcC hζ)).congr' ?_).limUnder_eq
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [resolvent, add_div]
  exact (integral_add (dens_int hB hcB ζ (mem_Ioi.mp hδ))
    (dens_int hC hcC ζ (mem_Ioi.mp hδ))).symm

lemma sum {I : Type} {s : Finset I} {b : I → V 3 → ℂ}
    (hb : ∀ i ∈ s, ContDiff ℝ ∞ (b i)) (hcb : ∀ i ∈ s, HasCompactSupport (b i))
    {ζ : V 4} (hζ : ζ ≠ 0) :
    abel (fun u => ∑ i ∈ s, b i u) ζ = ∑ i ∈ s, abel (b i) ζ := by
  have ht := tendsto_finsetSum s (fun i hi => tendsto (hb i hi) (hcb i hi) hζ)
  refine (ht.congr' ?_).limUnder_eq
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  simp only [resolvent, Finset.sum_div]
  exact (integral_finsetSum s
    (fun i hi => dens_int (hb i hi) (hcb i hi) ζ (mem_Ioi.mp hδ))).symm

lemma mul (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B)
    (c : ℂ) (hζ : ζ ≠ 0) :
    abel (fun u => c * B u) ζ = c * abel B ζ := by
  refine (((tendsto hB hcB hζ).const_mul c).congr' (Eventually.of_forall fun δ => ?_)).limUnder_eq
  simp only [resolvent, mul_div_assoc, integral_const_mul]

open scoped ComplexConjugate in
lemma conjugate (hB : ContDiff ℝ ∞ B) (hcB : HasCompactSupport B) (hζ : ζ ≠ 0) :
    abel (fun u => conj (B u)) (-ζ) = conj (abel B ζ) := by
  have ht := (Complex.continuous_conj.tendsto _).comp (tendsto hB hcB hζ)
  refine (ht.congr' (Eventually.of_forall fun δ => ?_)).limUnder_eq
  simp only [resolvent, Function.comp_apply, ← integral_conj, map_div₀, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, neg_dotProduct, Complex.ofReal_neg, mul_neg, neg_mul]

end Abel

/-! ## Radial symbol estimates -/

namespace Radial

open Micro Ultra

def radius (p : V 4) : ℝ := (brk p)⁻¹

lemma radius_pos (p : V 4) : 0 < radius p := inv_pos.mpr (brk_pos p)

/-- The scaled centers stay away from the radial origin; they even stay
away from zero scaled frequency if restricted to a high-frequency region. -/
lemma centers (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) {high : Prop} (hp : high → 1 ≲ ‖p‖) :
    ∃ s : Set Args, IsCompact s ∧ Ev (((x, radius p • p), radius p) ∈ s) ∧
      ∀ q ∈ s, (q.2 ≠ 0 ∨ q.1.2 ≠ 0) ∧ (high → q.1.2 ≠ 0) := by
  obtain ⟨C, _, hx⟩ := hx
  obtain ⟨D, hD⟩ : ∃ D : ℝ, Ev (high → 1 ≤ D * ‖p‖) := by
    by_cases h : high
    · obtain ⟨D, _, hD⟩ := hp h
      simpa only [h, true_implies, abs_one, abs_norm] using
        (show ∃ D : ℝ, Ev (|1| ≤ D * |‖p‖|) from ⟨D, hD⟩)
    · exact ⟨0, Ev.of_forall fun hv => (h hv).elim⟩
  simp only [abs_norm, abs_one, mul_one] at hx
  let K : Set Args := (Metric.closedBall 0 C ×ˢ Metric.closedBall 0 1) ×ˢ Icc 0 1
  let L : Set Args := {q | 1 ≤ q.2 + 4 * ‖q.1.2‖}
  let H : Set Args := {q | high → q.2 ≤ D * ‖q.1.2‖}
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_Icc
  have hL : IsClosed L :=
    isClosed_le continuous_const (continuous_snd.add
      (continuous_const.mul continuous_fst.snd.norm))
  have hH : IsClosed H := by
    by_cases h : high
    · simp only [H, h, true_implies]
      exact isClosed_le continuous_snd (continuous_const.mul continuous_fst.snd.norm)
    · simp [H, h]
  refine ⟨K ∩ (L ∩ H), hK.inter_right (hL.inter hH), (hx.and hD).mono ?_, ?_⟩
  · rintro i ⟨hx',hD'⟩
    have hr := (radius_pos p).le
    have hb : radius p * brk p = 1 := inv_mul_cancel₀ (brk_pos p).ne'
    have hl : brk p ≤ 1 + 4 * ‖p‖ := by simpa using brk_le p
    simp only [K, L, H, mem_inter_iff, mem_prod, mem_ofPred, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hr]
    refine ⟨⟨⟨hx', ?_⟩, hr, inv_le_one_of_one_le₀ (one_le_brk _)⟩, ?_, fun h => ?_⟩
    · exact (mul_le_mul_of_nonneg_left (norm_le_brk p) hr).trans_eq hb
    · simpa only [hb, mul_add, mul_one, mul_left_comm (radius p) 4] using
        mul_le_mul_of_nonneg_left hl hr
    · simpa only [mul_one, mul_left_comm (radius p) D] using
        mul_le_mul_of_nonneg_left (hD' h) hr
  · intro q hq
    by_cases he : q.1.2 = 0
    · have hpos : 0 < q.2 := lt_of_lt_of_le zero_lt_one (by simpa [L, he] using hq.2.1)
      refine ⟨Or.inl hpos.ne', fun h => (hpos.not_ge ?_).elim⟩
      simpa [he] using hq.2.2 h
    exact ⟨Or.inr he, fun _ => he⟩

/-- Smoothness of a radial presentation implies symbol estimates. -/
lemma symbol {high : Prop} (m : ℝ) (f : PS 4 → ℂ) (F : Args → ℂ)
    (hd : ∀ q : Args, (q.2 ≠ 0 ∨ q.1.2 ≠ 0) → (high → q.1.2 ≠ 0) → ContDiffAt ℝ ∞ F q)
    (hscale : ∀ (y ξ p : V 4), (high → ξ ≠ 0) →
      f (y, ξ) = brk p ^ m • F ((y, radius p • ξ), radius p))
    (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) (hp : high → 1 ≲ ‖p‖) :
    SymbolAt Budget.base 1 m f x p := by
  obtain ⟨s, hc, hs, hv⟩ := centers x p hx hp
  let g : Hy (PS 4 → Args) := fun z => ((x, radius p • p) + z, radius p)
  have hj : AllJetAt Budget.base 1 (fun z => F (g z)) 0 := by
    refine AllJetAt.comp_centered
      (AllJetAt.of_compact hc (fun q hq => hd q (hv q hq).1 (hv q hq).2)
        (show Ev (g 0 ∈ s) by simpa only [g, add_zero] using hs)) ?_
    have hz : AllJetAt Budget.base 1 (fun z : PS 4 => z) 0 :=
      AllJetAt.id (by simp only [norm_zero]; exact Budget.Bound.zero)
    refine (hz.prodMk (AllJetAt.zero (F := ℝ))).congr (Ev.of_forall ?_)
    intro i
    exact Eventually.of_forall fun z => by simp [g]
  have hscaled := hj.const_smul (Budget.Bound.refl (brk p ^ m))
  unfold SymbolAt
  simp only [mul_one] at hscaled
  simp only [one_mul]
  refine hscaled.congr (hs.mono ?_)
  intro i hi
  let ξ := fun z : PS 4 => p + brk p • z.2
  have he : ∀ᶠ z in 𝓝 0, high → ξ z ≠ 0 := by
    by_cases h : high
    · have hn : radius p • p ≠ 0 := (hv _ hi).2 h
      have hξ : ξ 0 ≠ 0 := by
        simpa [ξ] using (show p ≠ 0 from fun h => hn (by rw [h, smul_zero]))
      have hcd : Continuous ξ :=
        continuous_const.add ((continuous_const (y := brk p)).smul continuous_snd)
      exact (hcd.continuousAt.eventually_ne hξ).mono fun _ he _ => he
    · exact Eventually.of_forall fun _ hv => (h hv).elim
  filter_upwards [he] with z hz
  change f (x + z.1, ξ z) = _
  rw [hscale _ (ξ z) p hz]
  have heq : radius p • ξ z = radius p • p + z.2 := by
    rw [show ξ z = _ + _ from rfl, smul_add, radius, inv_smul_smul₀ (brk_pos p).ne']
  rw [heq]
  rfl

noncomputable def adjustL : V 4 →ₗ[ℝ] V 4 where
  toFun := adjust
  map_add' x y := by
    funext i
    cases i using Fin.cases <;> simp [adjust, vecT_succ, space, mul_add]
  map_smul' r x := by
    funext i
    cases i using Fin.cases <;> simp [adjust, vecT_succ, space, mul_left_comm]

lemma adjust_ne {ξ : V 4} (hξ : ξ ≠ 0) : adjust ξ ≠ 0 := by
  intro h
  apply hξ
  funext i
  have := congrFun h i
  cases i using Fin.cases <;> simpa [adjust, vecT_succ, space] using this

def F (A : Amp) (q : Args) : ℂ :=
  front A (((q.1.1, adjust q.1.2), q.2),0)

def D (A : Amp) (q : Args) : ℂ :=
  segDeriv (F A) (q.1, 0) q (0,1)

variable {A : Amp} (h : ContDiff ℝ ∞ A) (hc : HasCompactSupport A)

include h hc

lemma cd {q : Args} (hq : q.2 ≠ 0 ∨ q.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (F A) q :=
  (front_cd h hc (hq.imp id adjust_ne)).comp q
    (((contDiffAt_fst.fst.prodMk
        ((adjustL.toContinuousLinearMap.contDiff.comp contDiff_fst.snd).contDiffAt)
      ).prodMk contDiffAt_snd).prodMk contDiffAt_const)

lemma cd_exact : ContDiff ℝ ∞ (chartSymbol A) := by
  have he : chartSymbol A = fun z => F A (z,1) :=
    funext fun z => exact_front h hc z.1 z.2
  rw [he]
  exact contDiff_iff_contDiffAt.mpr fun z =>
    (cd h hc (Or.inl one_ne_zero)).comp z (contDiffAt_id.prodMk contDiffAt_const)

lemma cd_segment {q : Args} (hq : q.1.2 ≠ 0) :
    ∀ y ∈ segment ℝ (q.1, 0) q, ContDiffAt ℝ ∞ (F A) y := by
  rintro _ ⟨a, b, _, _, hab, rfl⟩
  refine cd h hc (Or.inr ?_)
  simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    ← add_smul, hab, one_smul] using hq

lemma cd_D {q : Args} (hq : q.1.2 ≠ 0) : ContDiffAt ℝ ∞ (D A) q := by
  have hd : ContDiffAt ℝ ∞ (fun z => segDeriv (F A) (z.1, 0) z) q :=
    (TendsCAt.segDeriv (l := pure ())
      (contDiffAt_fst.prodMk contDiffAt_const).tendsCAt contDiffAt_id.tendsCAt
      (fun y hy => (cd_segment h hc hq y hy).tendsCAt) (by simp) (by simp)).contDiffAt
  exact hd.clm_apply contDiffAt_const

lemma increment {q : Args} (hq : q.1.2 ≠ 0) :
    F A q - F A (q.1, 0) = q.2 • D A q := by
  have he := segDeriv_apply_sub
    (fun y hy => (cd_segment h hc hq y hy).of_le (by simp))
  have hi : q - (q.1, 0) = q.2 • (0, 1) := by ext <;> simp
  rw [← he, hi, map_smul]
  rfl

lemma exact_scaled (x ξ : V 4) {r : ℝ} (hr : 0 < r) :
    chartSymbol A (x, ξ) = r • F A ((x, r • ξ),r) := by
  have he : r • adjust ξ = adjust (r • ξ) := (adjustL.map_smul r ξ).symm
  rw [exact_front h hc, front_scale A x _ 1 hr, mul_one, he]
  rfl

lemma frozen_scaled (x ξ : V 4) (hξ : ξ ≠ 0) {r : ℝ} (hr : 0 < r) :
    frozen A (x, ξ) = r • F A ((x, r • ξ),0) := by
  have he : r • adjust ξ = adjust (r • ξ) := (adjustL.map_smul r ξ).symm
  rw [frozen, abel_front h hc x (adjust_ne hξ), front_scale A x _ 0 hr, mul_zero, he]
  rfl

lemma exact_symbol (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) :
    SymbolAt Budget.base 1 (-1) (chartSymbol A) x p := by
  refine symbol (high := False) _ _ (F A)
    (fun _ hq _ => cd h hc hq) ?_ x p hx False.elim
  intro y ξ z _
  rw [Real.rpow_neg_one]
  exact exact_scaled h hc y ξ (radius_pos z)

lemma remainder_symbol (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) (hp : 1 ≲ ‖p‖) :
    SymbolAt Budget.base 1 (-2) (chartSymbol A - frozen A) x p := by
  refine symbol (high := True) _ _ (D A)
    (fun _ _ hq => cd_D h hc (hq trivial)) ?_ x p hx (fun _ => hp)
  intro y ξ z hξ
  have hξ' := smul_ne_zero (radius_pos z).ne' (hξ trivial)
  rw [Pi.sub_apply, exact_scaled h hc y ξ (radius_pos z),
    frozen_scaled h hc y ξ (hξ trivial) (radius_pos z), ← smul_sub,
    increment h hc (q := ((y,_),radius z)) hξ', smul_smul,
    Real.rpow_neg (brk_pos _).le, Real.rpow_two, ← inv_pow, sq]
  rfl

end Radial

open Micro Ultra

/-- In particular one has symbol estimates for any smooth homogeneous symbol
in a high-frequency regime. -/
public theorem symbolAt_of_homogeneous (m : ℝ) (f : PS 4 → ℂ)
    (hd : ∀ z : PS 4, z.2 ≠ 0 → ContDiffAt ℝ ∞ f z)
    (hs : ∀ (y ξ : V 4) (r : ℝ), ξ ≠ 0 → 0 < r → f (y, r • ξ) = r ^ m • f (y, ξ))
    (x p : Hy (V 4)) (hx : ‖x‖ ≲ 1) (hp : 1 ≲ ‖p‖) :
    SymbolAt Budget.base 1 m f x p := by
  refine Radial.symbol (high := True) m f (fun q => f q.1)
    (fun _ _ h => (hd _ (h trivial)).comp _ contDiffAt_fst) ?_ x p hx (fun _ => hp)
  intro y ξ z hξ
  dsimp only
  rw [hs y ξ _ (hξ trivial) (Radial.radius_pos z), Radial.radius,
    Real.inv_rpow (brk_pos z).le, smul_inv_smul₀ (Real.rpow_pos_of_pos (brk_pos z) _).ne']

public theorem provider : API where
  tendsto_abel := Abel.tendsto
  abel_eq_resolvent := Abel.away
  abel_phase := Abel.phase_eq
  abel_smul := Abel.scale
  abel_zero := Abel.zero
  abel_add := Abel.add
  abel_mul := Abel.mul
  abel_sum := Abel.sum
  abel_conj := Abel.conjugate
  contDiffAt_abel := Abel.smooth
  contDiff_chartSymbol := Radial.cd_exact
  symbolAt_chartSymbol := Radial.exact_symbol
  symbolAt_sub_frozen := Radial.remainder_symbol

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.RM.Osc.provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.Osc
