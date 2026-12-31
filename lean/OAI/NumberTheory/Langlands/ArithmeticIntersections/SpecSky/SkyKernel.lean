module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySamples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernel
public import Mathlib.Probability.Kernel.Defs
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkySmooth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyBohr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelTests.KernelExtension
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.Beta

/-!
# Disintegrating the positive-time sky defect
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands Langlands

open Multiplicative
open scoped Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}
variable [T2Space G] [SecondCountableTopology G]

/-! ## Positivity of the sky defect -/

section

lemma raw_limit [∀ p, IsFiniteMeasure (h p)]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {f : ι → TimeGroup G → ℂ} {g : TimeGroup G → ℂ} {K C}
    (hK : IsCompact K)
    (hf : ∀ᶠ i in l, Continuous (f i) ∧ support (f i) ⊆ K ∧ ∀ z, ‖f i z‖ ≤ C)
    (hg : ∀ z, Tendsto (fun i ↦ f i z) l (𝓝 (g z))) :
    Tendsto (fun i ↦ rawKernel S h (f i)) l (𝓝 (rawKernel S h g)) := by
  unfold rawKernel
  apply Tendsto.sub
  · suffices ∀ (P : TimeGroup G → ℂ), Continuous P →
        Tendsto (fun i ↦ ∫ z, P z * f i z ∂kappa G) l (𝓝 (∫ z, P z * g z ∂kappa G)) from
      this _ (by fun_prop)
    intro P hP
    apply tendsto_integral_filter_of_dominated_convergence (K.indicator fun z ↦ ‖P z‖ * C)
    · exact hf.mono fun _ p ↦ (hP.mul p.1).aestronglyMeasurable
    · exact hf.mono fun i p ↦ .of_forall fun z ↦ by
        by_cases h : z ∈ K
        · simpa [h] using mul_le_mul_of_nonneg_left (p.2.2 z) (norm_nonneg (P z))
        · simp [h, show f i z = 0 from not_ne_iff.mp (fun h' ↦ h (p.2.1 h'))]
    · exact (integrable_indicator_iff hK.measurableSet).mpr
        ((hP.norm.mul continuous_const).continuousOn.integrableOn_compact hK)
    · exact .of_forall fun z ↦ (hg z).const_mul _
  obtain ⟨a,ha⟩ := (hK.image continuous_fst.toAdd.abs).bddAbove
  let J := (finite_primeTime_le a).toFinset
  have e {u : TimeGroup G → ℂ} (hu : support u ⊆ K) :
      ∑' q, rawKernelTerm S h u q = ∑ q ∈ J, rawKernelTerm S h u q :=
    tsum_eq_sum fun q hq ↦ rawKernelTerm_eq_zero _ _
      (fun _ hz ↦ ha ⟨_,hu hz,rfl⟩) (by simpa [J] using hq)
  have gK : support g ⊆ K := by
    intro z hz; by_contra he
    exact hz (tendsto_nhds_unique (hg z)
      (tendsto_const_nhds.congr' (hf.mono fun i p ↦
        (not_ne_iff.mp fun hw ↦ he (p.2.1 hw)).symm)))
  rw [e gK]
  refine (tendsto_finsetSum (f := fun q i ↦ rawKernelTerm S h (f i) q) J
    (fun q _ ↦ ?_)).congr' (hf.mono fun _ p ↦ (e p.2.1).symm)
  have t (P : G → TimeGroup G) (hP : Continuous P) :
      Tendsto (fun i ↦ ∫ y, f i (P y) ∂h q.1) l (𝓝 (∫ y, g (P y) ∂h q.1)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
      (hf.mono fun _ p ↦ (p.1.comp hP).aestronglyMeasurable)
      (hf.mono fun _ p ↦ .of_forall fun _ ↦ p.2.2 _) (integrable_const _)
      (.of_forall fun _ ↦ hg _)
  exact ((t _ (by fun_prop)).add (t _ (by fun_prop))).const_mul _

variable {F H : TimeGroup G → ℂ}

/-- Defect of the sky. -/
def D (s : SpecSky E S h) (F : TimeGroup G → ℂ) :=
  rawKernel S h F - 2 * s.L (hat F)

variable (s)

omit [SecondCountableTopology G] in
lemma D_add (k : Fine F) (l : Fine H) : s.D (F+H) = s.D F + s.D H := by
  have := s.input.prob
  rw [D, rawKernel_add _ _ k.signal l.signal, hat_add k.signal l.signal,
    L_add (k.fast s) (l.fast s), D,D]
  ring

omit [T2Space G] [SecondCountableTopology G] in
lemma D_smul (c : ℂ) : s.D (c • F) = c * s.D F := by
  rw [D, rawKernel_smul, hat_smul, L_smul,D]
  ring

lemma D_star (k : Fine F) : s.D (star F) = conj (s.D F) := by
  rw [D,L_hat_star s k,D,map_sub,map_mul,map_ofNat]
  rw [← rawKernel_conj]; rfl

variable {s}

open scoped Pointwise in
private lemma delta_raw {d : ℕ → Profile G} (hd : Delta d) (db : ∀ n, Bright (d n))
    [∀ p, IsFiniteMeasure (h p)] {f} (hf : Bright f) :
    Tendsto (fun n ↦ rawKernel S h (corr (d n) f)) atTop (𝓝 (rawKernel S h (color f))) := by
  change Fine (color f) at hf
  have e (n z) : corr (d n) f z = ∫ y, d n y • color f (y*z) ∂kappa G := by
    unfold corr mulCorr
    simp [color, Complex.real_smul]
  obtain ⟨K,hK,dk⟩ := hd.support
  obtain ⟨C,hC⟩ := hf.signal.bdd
  apply raw_limit (C := C) (hK.inv.mul hf.compact)
  · filter_upwards [dk] with n hn
    refine ⟨(hf.corr (Fine.signal (db n))).continuous, ?_, fun z ↦ ?_⟩
    · intro z hz
      have : ∃ y, d n y ≠ 0 ∧ color f (y*z) ≠ 0 := by
        by_contra! h
        apply hz
        rw [e, integral_eq_zero_of_ae]
        exact .of_forall fun y ↦ smul_eq_zero.mpr (or_iff_not_imp_left.mpr (h y))
      obtain ⟨y,a,b⟩ := this
      exact ⟨y⁻¹,Set.inv_mem_inv.mpr (hn a),y*z,subset_closure b,by simp⟩
    · rw [e]
      apply (norm_integral_le_of_norm_le
        ((d n).isSignal.integrable.mul_const C) (.of_forall fun y ↦ ?_)).trans
      · rw [integral_mul_const, show (∫ y, d n y ∂kappa G) = 1 from hd.prob n, one_mul]
      · rw [norm_smul,Real.norm_of_nonneg ((d n).nonneg y)]
        exact mul_le_mul_of_nonneg_left (hC _) ((d n).nonneg y)
  · intro z
    simp only [e]
    simpa using hd.weak (f := fun y ↦ color f (y*z)) (hf.right z).continuous
      ⟨C,fun _ ↦ hC _⟩

omit [SecondCountableTopology G] in
private lemma cross_le (he : s.Exact) {g f : Profile G}
    (hg : Bright g) (hf : Bright f) (dis : ∀ z, g z * f z = 0) :
    s.cross (spec g) (spec f) ≤ rawCross S h g f := by
  have a := s.input.mixed IsSignal.zero g.isSignal f.isSignal le_rfl g.nonneg f.nonneg
    (.of_forall dis)
  rw [zero_add, zero_add] at a
  have a := (add_le_add_right (show (0:EReal) ≤ E 0 by positivity) _).trans a
  rw [add_zero, he.bright hg, he.bright hf] at a
  change (E (g+f : Profile G) : EReal) ≤ _ at a
  rwa [he.bright (hg.add hf), map_add, q_add (hg.fast s) (hf.fast s), ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, add_le_add_iff_left] at a

private lemma positive_real (he : s.Exact) {f} (hf : Bright f) {δ : ℝ} (hp : 0 < δ)
    (gap : ∀ z, z.1.toAdd ≤ δ → f z = 0) :
    0 ≤ (s.D (color f)).re := by
  have := s.input.prob
  obtain ⟨d,hd,db⟩ := bright_delta (G := G)
  have k : s.cross 1 (spec f) ≤ (rawKernel S h (color f)).re := by
    apply le_of_tendsto_of_tendsto ((hf.fast s).melts.cross (hd.drifts s))
      ((Complex.continuous_re.tendsto _).comp (delta_raw hd db hf))
    filter_upwards [hd.shrinks _ (ge_mem_nhds hp)] with n hn
    rw [comp_apply,rawKernel_corr,Complex.ofReal_re]
    exact cross_le he (db n) hf fun z ↦ mul_eq_zero.mpr
      (or_iff_not_imp_left.mpr fun hz ↦ gap z (hn z hz))
  rw [cross, star_one, mul_one] at k
  simp [D]
  exact k

lemma Exact.positive (he : s.Exact) (hf : Fine F) {δ : ℝ} (hp : 0 < δ)
    (gap : ∀ z, z.1.toAdd ≤ δ → F z = 0) (nn : ∀ z, 0 ≤ (F z).re) :
    0 ≤ (s.D F).re := by
  let f : Profile G := ⟨_, hf.signal.map Complex.continuous_re rfl, nn⟩
  have e : color f = (2⁻¹:ℂ) • (F + star F) := by
    funext z; simp [color,f,Complex.add_conj]
  have k : Bright f := by
    rw [Bright,e]
    exact (hf.add hf.starred).smul _
  have a := positive_real he k hp fun z hz ↦ by
    change (F z).re = 0
    simp [gap z hz]
  rw [e,D_smul,D_add s hf hf.starred,D_star s hf,Complex.add_conj] at a
  simpa using a

end

/-! ## Disintegrating the positive-time sky defect -/

section

open ProbabilityTheory

variable {f : ℝ → ℂ}

omit [SecondCountableTopology G] in
private lemma D_scalar (s : SpecSky E S h) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hp : ∀ x ≤ 0, f x = 0) :
    s.D (fun z ↦ f z.1.toAdd) = ∫ x, f x ∂betaMeasure S := by
  have := s.input.prob
  rw [D,rawKernel_eq_scalar _ _ (Fine.time hf hc).signal f (fun _ ↦ rfl)]
  have p (g : G) : (1 : UDual G).poly 1 g = 1 := by simp [UDual.poly]
  rw [show (fun z ↦ f z.1.toAdd) = sep f ((1 : UDual G).poly 1) by funext z; simp [sep,p],
    L_hat_poly s hf hc,p,s.M_one]
  have a := s.scalar.represents f hf hc
  have v := scalarResidual_variation s.input.sparse
  have b := (inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).2
  have e : (∫ x, f (-x) ∂betaMeasure S) = 0 :=
    integral_eq_zero_of_ae ((betaMeasure_ae_pos S).mono fun x hx ↦ hp _ (by linarith))
  simp [hp 0 le_rfl,e] at b
  rw [b] at a
  apply (mul_right_inj' (show (2:ℂ)*π ≠ 0 by simp [Real.pi_ne_zero])).mp
  rw [mul_sub, ← a]
  field_simp
  ring

private def tilt (n x : ℝ) := Real.smoothTransition (n*x - 1) * x

private lemma tilt_zero {n x} (h : n*x ≤ 1) : tilt n x = 0 := by
  rw [tilt,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

private lemma tilt_nn {n} (hn : 0 < n) (x) : 0 ≤ tilt n x := by
  rcases le_total x 0 with h|h
  · exact (tilt_zero ((mul_nonpos_of_nonneg_of_nonpos hn.le h).trans zero_le_one)).ge
  · exact mul_nonneg (Real.smoothTransition.nonneg _) h

private lemma tilt_full {n x} (h : 2 ≤ n*x) : tilt n x = x := by
  rw [tilt,Real.smoothTransition.one_of_one_le (by linarith),one_mul]

private lemma tilt_smooth (n) : ContDiff ℝ ∞ (fun x ↦ (tilt n x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_id)

private def margin (S) := weightMeasure (betaMeasure S) abs

private lemma finite (hs : IsSparse S) : IsFiniteMeasure (margin S) := by
  apply (integrable_const_iff_isFiniteMeasure (show (1:ℝ) ≠ 0 by simp)).mp
  rw [margin,integrable_weightMeasure (by fun_prop) abs_nonneg]
  simpa using hs.integrable_beta_id.abs

private def tilted (s : SpecSky E S h) (F : ℝ × G → ℂ) (u : ℂ) : Prop :=
  Fine (G := G) F ∧ Tendsto (fun n ↦ s.D (fun z ↦ tilt n z.1.toAdd * F z)) atTop (𝓝 u)

private lemma tests (he : s.Exact) : KernelTests (margin S) (tilted s) where
  regular h := ⟨h.1.continuous,h.1.compact⟩
  add h k := by
    refine ⟨h.1.add k.1,(h.2.add k.2).congr fun n ↦ ?_⟩
    rw [← D_add s (h.1.time_mul (tilt_smooth n)) (k.1.time_mul (tilt_smooth n))]
    congr 1; funext z; exact (mul_add ..).symm
  smul c {_ _} h := by
    refine ⟨h.1.smul c,(h.2.const_mul c).congr fun n ↦ ?_⟩
    rw [← D_smul]
    congr 1; funext z; exact mul_left_comm ..
  positive h nn := by
    apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp h.2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    apply he.positive (h.1.time_mul (tilt_smooth n)) (one_div_pos.mpr hn)
    · intro z hz
      simp [tilt_zero ((le_div_iff₀' hn).mp hz)]
    · intro z; simpa using mul_nonneg (tilt_nn hn z.1.toAdd) (nn z)

  scalar {g} hg hc := by
    refine ⟨.time hg hc,?_⟩
    let U (n x : ℝ) := (tilt n x : ℂ) * g x
    suffices Tendsto (fun n ↦ ∫ x, U n x ∂betaMeasure S) atTop (𝓝 (∫ x, g x ∂margin S)) by
      apply this.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (D_scalar s ((tilt_smooth n).mul hg) hc.mul_left fun x hx ↦ by
        simp [tilt_zero ((mul_nonpos_of_nonneg_of_nonpos hn.le hx).trans zero_le_one)]).symm
    rw [margin, integral_weightMeasure (by fun_prop) abs_nonneg]
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg.continuous
    apply tendsto_integral_filter_of_dominated_convergence _ _ _
      (s.input.sparse.integrable_beta_id.mul_const C)
    · refine (betaMeasure_ae_pos S).mono fun x hx ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (2/x)] with n hn
      unfold U; rw [tilt_full ((div_le_iff₀ hx).mp hn), abs_of_pos hx,Complex.real_smul]
    · exact .of_forall fun n ↦ ((tilt_smooth n).mul hg).continuous.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine (betaMeasure_ae_pos S).mono fun x hx ↦ ?_
      unfold U; rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (tilt_nn hn _)]
      exact mul_le_mul (mul_le_of_le_one_left hx.le (Real.smoothTransition.le_one _))
        (hC _) (norm_nonneg _) hx.le

private lemma smooth_inverse {δ : ℝ} (hp : 0 < δ) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ x, δ ≤ x → x * g x = 1 := by
  let d (x : ℝ) := tilt (2/δ) x + (1 - Real.smoothTransition (2/δ*x-1))
  have hn : 0 < 2/δ := by positivity
  have nz (x) : 0 < d x := by
    rcases (Real.smoothTransition.le_one (2/δ*x-1)).lt_or_eq with h|h
    · exact add_pos_of_nonneg_of_pos (tilt_nn hn x) (by linarith)
    simp [d,tilt,h]
    by_contra! e
    have := Real.smoothTransition.zero_of_nonpos
      (show 2/δ*x-1 ≤ 0 from sub_nonpos.mpr
        ((mul_nonpos_of_nonneg_of_nonpos hn.le e).trans zero_le_one))
    linarith
  refine ⟨fun x ↦ ((d x)⁻¹:ℝ), Complex.ofRealCLM.contDiff.comp
    (ContDiff.inv ?_ (fun x ↦ (nz x).ne')), ?_⟩
  · unfold d tilt; fun_prop
  · intro x hx
    have : 1 ≤ 2/δ*x-1 := by nlinarith [div_mul_cancel₀ 2 hp.ne']
    have : d x = x := by simp [d,tilt,Real.smoothTransition.one_of_one_le this]
    simp [this,(hp.trans_le hx).ne']

/-- Kernel representing the defect on positive times. -/
structure Represents (s : SpecSky E S h) (K : Kernel ℝ G) : Prop where
  prob : IsMarkovKernel K
  eq {F} : Fine F → ∀ {δ : ℝ}, 0 < δ → (∀ z, z.1.toAdd ≤ δ → F z = 0) →
    s.D F = ∫ x, ∫ y, F (ofAdd x,y) ∂K x ∂betaMeasure S

lemma Exact.kernel (he : s.Exact) : ∃ K, s.Represents K := by
  have := finite s.input.sparse
  obtain ⟨K,hK,val⟩ := (tests he).exists_kernel
  refine ⟨K,hK,fun {F} hf {δ} hp hc ↦ ?_⟩
  obtain ⟨g,hg,e⟩ := smooth_inverse hp
  let H : TimeGroup G → ℂ := fun z ↦ g z.1.toAdd * F z
  have e' (z) : z.1.toAdd * H z = F z := by
    rcases le_total z.1.toAdd δ with h|h
    · simp [H,hc z h]
    · unfold H; rw [← mul_assoc,e _ h,one_mul]
  have m : tilted s H (s.D F) := by
    refine ⟨hf.time_mul hg,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (2/δ)] with n hn
    congr 1; funext z
    rcases le_total z.1.toAdd δ with h|h
    · simp [H,hc z h]
    · rw [tilt_full (by nlinarith [(div_le_iff₀ hp).mp hn]),e']
  rw [← val _ _ m,margin,integral_weightMeasure (by fun_prop) abs_nonneg]
  apply integral_congr_ae
  filter_upwards [betaMeasure_ae_pos S] with x hx
  rw [abs_of_pos hx,Complex.real_smul,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y ↦ e' (ofAdd x,y))

end

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
