module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Cutoff
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Tails
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.ArchMass
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.Wave
import OAI.NumberTheory.Langlands.PrimeLie
import OAI.NumberTheory.Langlands.DegreeOne
import OAI.NumberTheory.Langlands.CylExtend
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact.PlaceIntegral
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import OAI.NumberTheory.Langlands.TimeGroup.Majorant
import OAI.NumberTheory.Langlands.Prolong.RegField
import OAI.NumberTheory.Langlands.Proportion
import OAI.NumberTheory.Langlands.MotionIndex
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Arch

/-!
# Regularized wave formula

Using vanishing of diffusion, tests vanishing at 1 already satisfy the formula
by integrated contacts. Thus only the scalar calibration remains, as in P3.
-/

public section

noncomputable section

/-! # Only finitely many places contribute for cylindrical tests -/

namespace OAI.NumberTheory.Langlands

open _root_.Filter _root_.MeasureTheory _root_.NumberField Set TimeGroup

lemma FinPlace.log_q_gt_half {F : Type} [Field F] [NumberField F] (p : FinPlace F) :
    1/2 < Real.log p.q := by
  refine lt_of_lt_of_le ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 2) ?_)
  · have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h; linarith
  · exact_mod_cast p.one_lt_q

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

lemma PlacePt.time_bound {x : PlacePt K} (p : FinPlace ℚ) (hx : x.rational = p.toPlace)
    {z : TimeGroup K} (hz : z ∈ x.D) (h0 : z.1 ≠ 1) : Real.log p.q ≤ |z.1.toAdd| := by
  have ht : z.1.toAdd ∈ p.toPlace.times := hx ▸ (x.rational_times _).mpr ⟨_,hz,rfl⟩
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ht
  have hn0 : n ≠ 0 := fun h => h0 (by simpa [h] using hn.symm)
  have hp : 0 ≤ Real.log p.q := le_trans (by norm_num) p.log_q_gt_half.le
  rw [← hn, zsmul_eq_mul, abs_mul, abs_of_nonneg hp]
  exact le_mul_of_one_le_left hp (by exact_mod_cast Int.one_le_abs hn0)

variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}

lemma finite_place_image {s : Set (PlacePt K)} (hs : IsCompact s) (ι : ClosureHom ℚ F) :
    Set.Finite ((fun x => PlacePt.place x ι) '' s) := by
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover (placeFiber K ι) (isOpen_placeFiber K ι)
    (fun x _ => mem_iUnion.mpr ⟨x.place ι,rfl⟩)
  refine t.finite_toSet.subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,hv,e⟩ := mem_iUnion₂.mp (ht hx)
  change x.place ι ∈ t
  exact (mem_placeFiber .. |>.mp e) ▸ hv

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma PlacePt.reg_eq_zero {x : PlacePt K} (p : FinPlace ℚ) (hx : x.rational = p.toPlace)
    (f : TimeGroup K → E)
    (h1 : ∀ k : K, (1,k) ∈ x.D → f (1,k) = f 1)
    (hs : ∀ z, Real.log p.q ≤ |z.1.toAdd| → f z = 0) :
    Integrable (regSub x.rational f) x.symContact ∧ x.reg f = 0 := by
  have e : regSub x.rational f =ᵐ[x.symContact] 0 := by
    rw [x.ae_symContact]
    filter_upwards [x.good_contact.ae_mem] with z hz
    rw [regSub, hx]
    by_cases h : z.1 = 1
    · rcases z with ⟨t,k⟩
      obtain rfl : t = 1 := h
      simp [h1 k hz]
    · simp [regCut, hs z (time_bound p hx hz h), h]
  refine ⟨(integrable_congr e).mpr (integrable_zero ..), ?_⟩
  rw [reg, integral_congr_ae e, hx]
  simp [regCoeff]

lemma TimeGroup.CylTest.reg_hasCompactSupport [PrimeDistribution K]
    {f : TimeGroup K → E} (h : CylTest f) :
    HasCompactSupport (fun x : PlacePt K => x.reg f) := by
  have he : ∀ᶠ p : FinPlace ℚ in cofinite, ∀ x : PlacePt K,
      x.rational = p.toPlace → x.reg f = 0 := by
    obtain ⟨T,hT⟩ := h.hasCompactSupport.bddAbove_image
      (show ContinuousOn (fun z => |z.1.toAdd|) _ from Continuous.continuousOn (by fun_prop))
    obtain ⟨q,g,_,rfl⟩ := h.cylSmooth
    have ht : Tendsto (fun p : FinPlace ℚ => Real.log p.q) cofinite atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp FinPlace.tendsto_q_cofinite)
    filter_upwards [eventually_goodPrime_ker q.proj, ht.eventually (eventually_gt_atTop T)]
      with p hp ht x hx
    apply (PlacePt.reg_eq_zero p hx _ _ _).2
    · intro k hk
      have : q.proj k = 1 := hp x hx k hk
      simp [this]; rfl
    · intro z hz
      by_contra hn
      exact (ht.trans_le hz).not_ge (hT ⟨z, subset_tsupport _ hn, rfl⟩)
  let S := {p : FinPlace ℚ | ∀ x : PlacePt K, x.rational = p.toPlace → x.reg f = 0}
  have hS : Sᶜ.Finite := he
  let A := FinPlace.toPlace '' Sᶜ ∪ range NumberField.InfinitePlace.toPlace
  have hA : A.Finite := (hS.image _).union (finite_range _)
  have hc : IsCompact (⋃ p ∈ A, placeFiber K (.id ℚ) p) :=
    hA.isCompact_biUnion fun p _ => isCompact_placeFiber ..
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  refine mem_iUnion₂.mpr ⟨x.rational, ?_, rfl⟩
  cases e : x.rational with
  | finite p => exact Or.inl ⟨p, fun h => hx (h x e), rfl⟩
  | infinite p => exact Or.inr ⟨p,rfl⟩

end OAI.NumberTheory.Langlands

/-! # Absolute integral of symmetric contacts -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact

open _root_.MeasureTheory TimeGroup ProbabilityTheory
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

private noncomputable def weight (z : TimeGroup K) :=
  ENNReal.ofReal (Real.exp (-z.1.toAdd / 2))

private lemma meas_w {G : Type} [MeasurableSpace G] : Measurable (weight (K := G)) :=
  have ht : Measurable (fun z : TimeGroup G => z.1.toAdd) := measurable_fst
  ht.neg.div_const 2 |>.exp |>.ennreal_ofReal

private noncomputable def kernel : Kernel (PlacePt K) (TimeGroup K) where
  toFun := PlacePt.symContact
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have e (x : PlacePt K) : x.symContact s = ∫⁻ z, s.indicator weight z ∂x.contact := by
      rw [PlacePt.symContact, unlambda, withDensity_apply _ hs, lintegral_indicator hs]
      rfl
    simp_rw [e]
    exact PlacePt.measurable_lintegral_contact ((meas_w.indicator hs).comp measurable_snd)

variable [Wave K] [WaveContact K]

lemma omega_lintegral {f : TimeGroup K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂Wave.omega K = ∫⁻ x, ∫⁻ z, f z ∂x.symContact ∂placeMeasure K := by
  have e (μ : Measure (TimeGroup K)) :
      ∫⁻ z, f z ∂unlambda μ = ∫⁻ z, (weight (K := K) * f) z ∂μ :=
    lintegral_withDensity_eq_lintegral_mul _ meas_w hf
  rw [← unlambda_lambda (Wave.omega K), e, lambda_lintegral (meas_w.mul hf)]
  simp_rw [PlacePt.symContact, e]

private lemma omega_eq :
    Wave.omega K = (kernel ∘ₖ Kernel.const Unit (placeMeasure K)) () := by
  rw [Measure.ext_iff_lintegral]
  intro f hf
  rw [Kernel.lintegral_comp _ _ _ hf]
  exact omega_lintegral hf

variable {E : Type*} [NormedAddCommGroup E] {f : TimeGroup K → E}

lemma ae_integrable (hf : Integrable f (Wave.omega K)) :
    ∀ᵐ x ∂placeMeasure K, Integrable f x.symContact := by
  rw [omega_eq] at hf
  exact hf.ae_of_comp

variable [NormedSpace ℝ E]

lemma integrable_integral (hf : Integrable f (Wave.omega K)) :
    Integrable (fun x => ∫ z, f z ∂x.symContact) (placeMeasure K) := by
  rw [omega_eq] at hf
  exact hf.integral_comp

lemma omega_integral (hf : Integrable f (Wave.omega K)) :
    ∫ z, f z ∂Wave.omega K = ∫ x, ∫ z, f z ∂x.symContact ∂placeMeasure K := by
  rw [omega_eq] at hf ⊢
  exact Kernel.integral_comp hf

end OAI.NumberTheory.Langlands.FundamentalCurve.WaveContact

/-! # All-point integrability and continuity of local terms -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] [WaveContact K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : TimeGroup K → E}

private lemma all_local (h : Continuous f) {g : TimeGroup K → ℝ} (hg : Integrable g (Wave.omega K))
    (hb : ∀ a z, ‖f (a * z * a⁻¹)‖ ≤ g z) (x : PlacePt K) :
    Integrable f x.symContact ∧
      ContinuousAt (fun y : PlacePt K => ∫ z, f z ∂y.symContact) x := by
  have hy : ∃ y : PlacePt K, y.rational = x.rational ∧ Integrable g y.symContact := by
    have hy' : ∀ᵐ y ∂placeProb K x.rational, Integrable g y.symContact := by
      rw [← restrict_placeMeasure]
      exact ae_restrict_of_ae (WaveContact.ae_integrable hg)
    exact ((placeProb_ae K x.rational).and hy').exists
  obtain ⟨y,he,hi⟩ := hy
  obtain ⟨a,rfl⟩ := (y.rational_eq x).mp he
  have hm : StronglyMeasurable f := h.stronglyMeasurable
  constructor
  · rw [PlacePt.symContact_smul, integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
    exact hi.mono' ((h.comp (by fun_prop)).aestronglyMeasurable) (ae_of_all _ (hb a))
  · have hc : Continuous (fun a : TimeGroup K => ∫ z, f z ∂(a • y).symContact) := by
      have e (a : TimeGroup K) : (∫ z, f z ∂(a • y).symContact) =
          ∫ z, f (a * z * a⁻¹) ∂y.symContact := by
        rw [PlacePt.symContact_smul]
        exact integral_map (by fun_prop) hm.aestronglyMeasurable
      simp_rw [e]
      apply continuous_of_dominated
      · intro; exact (h.comp (by fun_prop)).aestronglyMeasurable
      · exact fun a => ae_of_all _ (hb a)
      · exact hi
      · exact ae_of_all _ fun z => h.comp (by fun_prop)
    rw [ContinuousAt, ← y.isOpenMap_orbit.map_nhds_eq (by fun_prop)]
    exact Filter.tendsto_map'_iff.mpr (hc.tendsto a)

lemma local_test [Wave.Tails K] (h : CylTest f) (hc : Continuous f) (h0 : f 1 = 0) :
    Integrable f (Wave.omega K) ∧ (∀ x : PlacePt K, Integrable f x.symContact) ∧
    Continuous (fun x : PlacePt K => ∫ z, f z ∂x.symContact) := by
  obtain ⟨g,_,hg,hb⟩ := h.exists_conj_majorant h0 (ν := Wave.omega K) Wave.Tails.bound
  exact ⟨hg.mono' hc.aestronglyMeasurable (ae_of_all _ fun z => by simpa using hb 1 z),
    fun x => (all_local hc hg hb x).1, continuous_iff_continuousAt.mpr fun x =>
      (all_local hc hg hb x).2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg

/-!
# Restoring the regularization after a single common subtraction

Also for nonsmooth functions; this will be used for nuclear profiles in P3.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory _root_.NumberField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

@[expose] def clear {G : Type*} [One G] (f : TimeGroup G → E)
    (z : TimeGroup G) : E :=
  f z - bump z.1.toAdd • f 1

@[simp] lemma clear_one {G : Type*} [One G] (f : TimeGroup G → E) :
    clear f 1 = 0 := by simp [clear]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K) in
@[expose] def archFiber : Set (PlacePt K) :=
  placeFiber K (.id ℚ) (.infinite default)

private lemma reg_bump (h : ArchMass K) (x : PlacePt K) :
    Integrable (regSub x.rational (fun z => bump z.1.toAdd)) x.symContact ∧
    x.reg (fun z => bump z.1.toAdd) =
      (archFiber K).indicator (fun _ => 2 * archDist 0 bump) x := by
  obtain ⟨_,hc⟩ := bump_bound
  rcases he : x.rational with p|p
  · have hx : x ∉ archFiber K := by
      change x.rational ≠ .infinite _
      rw [he]; simp
    rw [Set.indicator_of_notMem hx, ← he]
    exact PlacePt.reg_eq_zero p he _ (fun _ _ => rfl)
      (fun z hz => bump_vanish (p.log_q_gt_half.le.trans hz))
  · have hx : x ∈ archFiber K := by
      change x.rational = .infinite _
      rw [he, Subsingleton.elim p default]
    rw [Set.indicator_of_mem hx, ← he]
    exact reg_even_arch h he bump_even bump_smooth.continuous bump_hasCompactSupport hc

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]

lemma reg_clear (h : ArchMass K) {f : TimeGroup K → E} {x : PlacePt K}
    (hf : Integrable (clear f) x.symContact) :
    Integrable (regSub x.rational f) x.symContact ∧
    x.reg f =
      (archFiber K).indicator (fun _ => (2 * archDist 0 bump) • f 1) x +
      ∫ z, clear f z ∂x.symContact := by
  obtain ⟨hi,hb⟩ := reg_bump h x
  have e : regSub x.rational f = fun z =>
      regSub x.rational (fun z => bump z.1.toAdd) z • f 1 + clear f z := by
    funext z
    simp only [regSub, clear, sub_smul, smul_assoc, Prod.fst_one, toAdd_one,
      bump_zero, one_smul]
    abel
  rw [PlacePt.reg, e]
  refine ⟨(hi.smul_const _).add hf, ?_⟩
  rw [integral_add (hi.smul_const _) hf, integral_smul_const,
    Set.indicator_smul_const (r := fun _ => 2 * archDist 0 bump)]
  beta_reduce
  rw [← hb, PlacePt.reg, add_smul, smul_assoc]
  simp [add_assoc]

variable [Wave K] [WaveContact K]

lemma integral_reg (h : ArchMass K) {f : TimeGroup K → E}
    (hf : Integrable (clear f) (Wave.omega K)) :
    (∀ᵐ x ∂placeMeasure K, Integrable (regSub x.rational f) x.symContact) ∧
    Integrable (fun x => x.reg f) (placeMeasure K) ∧
    (∫ x, x.reg f ∂placeMeasure K) =
      (2 * archDist 0 bump) • f 1 + ∫ z, clear f z ∂Wave.omega K := by
  have hae := (WaveContact.ae_integrable hf).mono (fun x hx => reg_clear h hx)
  let u := (2 * archDist 0 bump) • f 1
  have e : (fun x => x.reg f) =ᵐ[placeMeasure K]
      fun x => (archFiber K).indicator (fun _ => u) x + ∫ z, clear f z ∂x.symContact :=
    hae.mono fun _ => And.right
  have hA : MeasurableSet (archFiber K) := measurableSet_placeFiber ..
  have hm : placeMeasure K (archFiber K) = 1 := placeMeasure_apply ..
  have hi : Integrable ((archFiber K).indicator (fun _ => u)) (placeMeasure K) :=
    (integrable_indicator_iff hA).mpr (integrableOn_const (by rw [hm]; simp))
  have hj := WaveContact.integrable_integral hf
  refine ⟨hae.mono (fun _ => And.left), (hi.add hj).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add hi hj, integral_indicator hA, setIntegral_const,
    measureReal_def, hm, ENNReal.toReal_one, one_smul, ← WaveContact.omega_integral hf]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg

/-! # Regularization of smooth tests -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory TimeGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

lemma test_bump {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] :
    CylTest (fun z : TimeGroup K => bump z.1.toAdd) :=
  cylTest_of_time bump_smooth bump_hasCompactSupport

lemma test_clear {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {f : TimeGroup K → E} (hf : CylTest f) :
    CylTest (clear f) :=
  hf.sub (test_bump.smul_right (cylSmooth_const _))

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] [WaveContact K]
  [Wave.Tails K] {f : TimeGroup K → E}

private lemma clear_local (hf : CylTest f) :
    Integrable (clear f) (Wave.omega K) ∧
    (∀ x : PlacePt K, Integrable (clear f) x.symContact) ∧
    Continuous (fun x : PlacePt K => ∫ z, clear f z ∂x.symContact) :=
  local_test (test_clear hf) (test_clear hf).continuous (clear_one _)

lemma integrable_clear (hf : CylTest f) : Integrable (clear f) (Wave.omega K) :=
  (clear_local hf).1

variable [CompleteSpace E]

lemma integrable_regSub (h : ArchMass K) (hf : CylTest f) (x : PlacePt K) :
    Integrable (regSub x.rational f) x.symContact :=
  (reg_clear h ((clear_local hf).2.1 x)).1

lemma continuous_reg (h : ArchMass K) (hf : CylTest f) :
    Continuous (fun x : PlacePt K => x.reg f) := by
  obtain ⟨_,hi,hc⟩ := clear_local hf
  have e (x : PlacePt K) := (reg_clear h (hi x)).2
  simp_rw [e]
  have ha : IsClopen (archFiber K) :=
    ⟨(isCompact_placeFiber ..).isClosed, isOpen_placeFiber ..⟩
  exact (ha.continuous_indicator continuous_const).add hc

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg

/-! # Integrating functions constant over field orbits -/

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
variable {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

lemma place_integral_field {f : PlacePt K → ℂ} (x : Place F → PlacePt K)
    (hx : ∀ v, (x v).place ι = v)
    (hi : Integrable f (placeMeasure K))
    (he : ∀ a y, f (ZF.subtype K ι a • y) = f y) :
    (KF K ι).index * ∫ y, f y ∂placeMeasure K =
      ∑' v, (absDegree v.Comp : ℂ) * f (x v) := by
  let μ v := (placeMeasure K).restrict (placeFiber K ι v)
  have hμ : Measure.sum μ = placeMeasure K := sum_restrict_placeFiber ..
  rw [← hμ, integral_sum_measure (hμ.symm ▸ hi), ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  dsimp [μ]
  have hc (y) (hy : y ∈ placeFiber K ι v) : f y = f (x v) := by
    obtain ⟨a,rfl⟩ := (PlacePt.place_eq_place ι (x v) y).mp ((hx v).trans (Eq.symm hy))
    exact he ..
  rw [setIntegral_congr_fun (measurableSet_placeFiber K ι v)
      (show Set.EqOn f (fun _ => f (x v)) _ from fun y hy => hc y hy),
    setIntegral_const, measureReal_def, placeMeasure_placeFiber, KF.index]
  simp [Complex.real_smul]
  rw [← mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]

end OAI.NumberTheory.Langlands

/-! # Conjugations of extended tests -/

namespace OAI.NumberTheory.Langlands.TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K]
  {E : Type*} [Zero E] (H : OpenSubgroup K)

lemma extend_conj (a : TimeGroup H) (f : TimeGroup H → E) (z : TimeGroup K) :
    extend H f (incl H a * z * (incl H a)⁻¹) =
      extend H (fun w => f (a * w * a⁻¹)) z := by
  by_cases h : z.2 ∈ H
  · obtain ⟨w,rfl⟩ := (mem_range_incl H z).mpr h
    rw [← map_inv, ← map_mul, ← map_mul, extend_incl, extend_incl]
  have h' : (incl H a * z * (incl H a)⁻¹).2 ∉ H := by
    intro hc
    obtain ⟨w,hw⟩ := (mem_range_incl H _).mpr hc
    apply h
    apply (mem_range_incl H z).mp
    exact ⟨a⁻¹ * w * a, by simp [hw, mul_assoc]⟩
  rw [extend_eq_zero H _ h', extend_eq_zero H _ h]

end OAI.NumberTheory.Langlands.TimeGroup

/-! ## Main deductions -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.Filter _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [Wave K]

private theorem levy [Wave.NoDiffusion K] (w : Wave.Basic (Wave.L K) (Wave.omega K))
    {f : TimeGroup K → ℂ} (h : CylTest f) (h0 : f 1 = 0) (hi : Integrable f (Wave.omega K)) :
    Wave.L K f = ∫ z, f z ∂Wave.omega K := by
  let g := f ∘ Inv.inv
  have hg : CylTest g := h.comp_inv
  have ht : CylTest (f + g) := h.add hg
  have hi' : Integrable f ((Wave.omega K).map Inv.inv) := by rwa [w.map_inv_eq]
  have hm := (Homeomorph.inv (TimeGroup K)).measurableEmbedding
  have hig : Integrable g (Wave.omega K) := hm.integrable_map_iff.mp hi'
  have eg : (∫ z, g z ∂Wave.omega K) = ∫ z, f z ∂Wave.omega K := by
    conv_rhs => rw [← w.map_inv_eq]
    exact (hm.integral_map _).symm
  have el : Wave.L K g = Wave.L K f := w.inversion h
  have e := Wave.NoDiffusion.law ht (by intro; simp [g,add_comm]) (by simp [g,h0])
  rw [w.add h hg, el, integral_add' hi hig, eg] at e
  linear_combination e / 2

variable [Stabilizers K] [HasContact K] [WaveContact K] [Wave.Tails K]

theorem absolute_of
    (w : Wave.Basic (Wave.L K) (Wave.omega K)) (c : Calibrated K)
    (m : ArchMass K)
    (levyLike : ∀ f, CylTest f → f 1 = 0 → Integrable f (Wave.omega K) →
      Wave.L K f = ∫ z, f z ∂Wave.omega K) : Absolute K where
  wave {f} h := by
    let g : TimeGroup K → ℂ := fun z => bump z.1.toAdd
    have hg : CylTest (f 1 • g) := test_bump.const_smul _
    have e : f = f 1 • g + clear f := by
      ext z
      simp [g,clear]
      ring
    rw [(integral_reg m (integrable_clear h)).2.2]
    conv_lhs => rw [e]
    rw [w.add hg (test_clear h), w.smul _ test_bump, c,
      levyLike _ (test_clear h) (clear_one _) (integrable_clear h)]
    rw [smul_eq_mul, mul_comm (f 1)]
    rfl

theorem absolute [Wave.NoDiffusion K]
    (w : Wave.Basic (Wave.L K) (Wave.omega K)) (c : Calibrated K)
    (m : ArchMass K) : Absolute K :=
  absolute_of w c m fun _ => levy w

theorem laws [PrimeDistribution K] [Absolute K] (m : ArchMass K) : Laws K where
  integrable x {f} h := integrable_regSub m h x
  finite {F} _ _ ι {f} h := (finite_place_image h.reg_hasCompactSupport ι).subset
    (Set.image_mono (subset_tsupport _))
  field {F} _ _ {ι} {f} x hx h hc := by
    have ht : CylTest (extend (KF K ι) f) := h.extend
    rw [Wave.Lsub, Absolute.wave ht]
    apply place_integral_field ι x hx (integral_reg m (integrable_clear ht)).2.1
    intro a y
    rw [PlacePt.reg_smul_pt]
    congr 1
    ext z
    change extend _ f (incl _ a * z * (incl _ a)⁻¹) = _
    simp only [extend_conj, hc]

theorem cutoff (m : ArchMass K) : Cutoff K where
  finite {F} _ _ {ι} v P {f} h := P.reg_extend_finite v _ (integrable_regSub m (h.extend) _)
  infinite {F} _ _ {ι} v P {f} h := by
    obtain ⟨p,hp⟩ : ∃ p, P.pt.rational = .infinite p := by
      rw [← P.pt.restrict_rational ι, P.place]
      exact ⟨_,rfl⟩
    have ht : CylTest (extend (KF K ι) f) := h.extend
    refine ((tendsto_reg m hp (integrable_regSub m ht _)).const_mul _).congr ?_
    intro δ
    rw [P.integral_time_cut, mul_sub, extend_one, Complex.real_smul,
      ofReal_cutoffConst, mul_assoc]

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
