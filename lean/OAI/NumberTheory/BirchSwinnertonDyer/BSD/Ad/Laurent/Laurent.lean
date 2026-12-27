module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A globally linear Laurent coefficient

Around zero on ℂ. We choose a linear coefficient on *all* functions,
extending the usual one for holomorphic-on-punctured-disk functions.
Thus algebraic manipulations depend less on domains of definition.
-/


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent
open Filter
open scoped Topology ComplexConjugate


open scoped Real

variable {f g : ℂ → ℂ} {a b : ℂ}

private def Has (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0:ℝ), CircleIntegrable f 0 r ∧ circleIntegral f 0 r = a

private lemma Has.unique (h : Has f a) (h' : Has f b) : a = b := by
  obtain ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩ := (h.and h').exists
  rfl

private lemma Has.add (h : Has f a) (h' : Has g b) : Has (f+g) (a+b) := by
  filter_upwards [h, h'] with r ⟨hf, rfl⟩ ⟨hg, rfl⟩
  exact ⟨hf.add hg, circleIntegral.integral_add hf hg⟩

private lemma Has.smul (c : ℂ) (h : Has f a) : Has (c • f) (c • a) := by
  filter_upwards [h] with r ⟨hf, rfl⟩
  exact ⟨hf.const_smul, circleIntegral.integral_const_mul c f 0 r⟩

private lemma pick_contour : ∃ L : (ℂ → ℂ) →ₗ[ℂ] ℂ, ∀ f a, Has f a → L f = a := by
  let S : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | ∃ a, Has f a}
      add_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨_, ha.add hb⟩
      zero_mem' := by
        refine ⟨0, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)

        exact ⟨ContinuousOn.circleIntegrable hr.le continuousOn_const, by simp [circleIntegral]⟩
      smul_mem' := by rintro c _ ⟨a, ha⟩; exact ⟨_, ha.smul c⟩ }
  choose L h using show ∀ x : S, ∃ a, Has x.1 a from fun x => x.2
  let L' : S →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := fun x y => (h _).unique ((h x).add (h y))
      map_smul' := fun c x => (h _).unique ((h x).smul c) }
  obtain ⟨A, hA⟩ := L'.exists_extend
  refine ⟨A, fun f a hf => ?_⟩
  let x : S := ⟨f, ⟨a,hf⟩⟩
  exact (LinearMap.congr_fun hA x).trans ((h x).unique hf)

/-- A linear extension of Laurent coefficient around zero. -/
def coeff (n : ℤ) : (ℂ → ℂ) →ₗ[ℂ] ℂ :=
  (2 * π * Complex.I)⁻¹ • pick_contour.choose.comp (LinearMap.mulLeft ℂ (fun z => z ^ (-n-1)))

private lemma coeff_of_has (n : ℤ) (h : Has (fun z => z ^ (-n-1) * f z) a) :
    coeff n f = (2 * π * Complex.I)⁻¹ * a :=
  congrArg _ (pick_contour.choose_spec _ _ h)

variable {n : ℤ} {R : ℝ}

/-- Circles compute the coefficient for any function analytic on a punctured disk. -/
lemma coeff_circle (n : ℤ) (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → AnalyticAt ℂ f z) :
    coeff n f = (2 * π * Complex.I)⁻¹ * ∮ z in C(0,R), z ^ (-n-1) * f z := by
  apply coeff_of_has
  filter_upwards [Ioc_mem_nhdsGT hR] with r ⟨hr,h⟩
  let F (z : ℂ) := z ^ (-n-1) * f z
  have hd z (hz : r ≤ ‖z‖) (h' : ‖z‖ ≤ R) : DifferentiableAt ℂ F z := by
    have ne : z ≠ 0 := norm_pos_iff.mp (hr.trans_le hz)
    exact (differentiableAt_id.zpow (Or.inl ne)).mul (hf z ne h').differentiableAt
  constructor
  · apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact (hd z hz.ge (hz.le.trans h)).continuousAt.continuousWithinAt
  · refine (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hr h Set.countable_empty ?_ ?_).symm
    · intro z hz
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball,
        dist_zero_right, not_lt] at hz
      exact (hd z hz.2 hz.1).continuousAt.continuousWithinAt
    · intro z hz
      simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
        not_le] at hz
      exact hd z hz.1.2.le hz.1.1.le

/-- Cauchy estimate, all Laurent modes. -/
lemma norm_coeff_le (n : ℤ) (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → AnalyticAt ℂ f z)
    {B : ℝ} (hbound : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B) :
    ‖coeff n f‖ ≤ R ^ (-n) * B := by
  rw [coeff_circle n hR hf, norm_mul, norm_inv, norm_mul, Complex.norm_I, mul_one,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat]
  have h := circleIntegral.norm_integral_le_of_norm_le_const
    (c := 0) (C := R ^ (-n-1) * B) hR.le (f := fun z => z ^ (-n-1) * f z)
  rw [zpow_sub₀ hR.ne', zpow_one] at h
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * π)]
  conv_rhs => rw [show 2 * π * (R ^ (-n) * B) =
      2 * π * R * (R ^ (-n) / R * B) by field_simp]
  apply h
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  rw [norm_mul, norm_zpow, hz, zpow_sub₀ hR.ne', zpow_one]
  exact mul_le_mul_of_nonneg_left (hbound z hz) (by positivity)

private lemma contour_congr (h : f =ᶠ[𝓝[≠] 0] g) :
    pick_contour.choose f = pick_contour.choose g := by
  rw [← sub_eq_zero, ← map_sub]
  apply pick_contour.choose_spec
  obtain ⟨r,hr,he⟩ := Metric.mem_nhdsWithin_iff.mp h
  filter_upwards [Ioo_mem_nhdsGT hr] with R ⟨hR,hR'⟩
  have hh : Set.EqOn (f-g) (fun _ => 0) (Metric.sphere 0 R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    apply sub_eq_zero.mpr
    exact he ⟨by simpa [hz], by simpa using (norm_pos_iff.mp (hz.symm ▸ hR))⟩
  refine ⟨ContinuousOn.circleIntegrable hR.le (continuousOn_const.congr hh), ?_⟩
  rw [circleIntegral.integral_congr hR.le hh]
  simp [circleIntegral]

lemma coeff_congr (n : ℤ) (h : f =ᶠ[𝓝[≠] 0] g) : coeff n f = coeff n g :=
  congrArg ((2 * π * Complex.I)⁻¹ * ·)
    (contour_congr ((EventuallyEq.refl _ (fun z : ℂ => z ^ (-n-1))).mul h))

lemma coeff_shift (n m : ℤ) (f : ℂ → ℂ) :
    coeff n (fun z => z ^ m * f z) = coeff (n-m) f := by
  change (2 * π * Complex.I)⁻¹ * pick_contour.choose _ =
    (2 * π * Complex.I)⁻¹ * pick_contour.choose _
  apply congrArg
  apply contour_congr
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply]
  rw [← mul_assoc, ← zpow_add₀ hz, show -n-1+m = -(n-m)-1 by omega]

lemma coeff_nat (k : ℕ) (hf : AnalyticAt ℂ f 0) :
    coeff k f = iteratedDeriv k f 0 / k.factorial := by
  obtain ⟨R,hR,hf⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 R) :=
    fun _ hz => (hf hz).differentiableAt.differentiableWithinAt
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hR k
  simp only [sub_zero, one_div, smul_eq_mul] at hc
  rw [coeff_circle _ hR (fun _ _ hz => hf (by simpa)), show -(k:ℤ)-1 = -↑(k+1) by omega]
  simp only [zpow_neg, zpow_natCast, hc]
  rw [div_eq_mul_inv, mul_assoc (_ * Complex.I), inv_mul_cancel_left₀
    (mul_ne_zero (by simp [Real.pi_ne_zero]) Complex.I_ne_zero)]
  ring

lemma coeff_zero (hf : AnalyticAt ℂ f 0) : coeff 0 f = f 0 := by
  simpa using coeff_nat 0 hf

lemma coeff_one (hf : AnalyticAt ℂ f 0) : coeff 1 f = deriv f 0 := by
  simpa using coeff_nat 1 hf

lemma coeff_negative (hf : AnalyticAt ℂ f 0) (hn : n < 0) : coeff n f = 0 := by
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = -↑(k+1) := ⟨(-n-1).toNat, by omega⟩
  rw [← zero_sub, ← coeff_shift]
  simp only [zpow_natCast]
  rw [coeff_zero (by fun_prop)]
  simp

-- Convenient linearity wrappers for unapplied functions.
lemma coeff_const_mul (n : ℤ) (a : ℂ) (f : ℂ → ℂ) :
    coeff n (fun z => a * f z) = a * coeff n f :=
  (coeff n).map_smul a f

lemma coeff_mul_const (n : ℤ) (f : ℂ → ℂ) (a : ℂ) :
    coeff n (fun z => f z * a) = coeff n f * a := by
  simpa only [mul_comm a] using coeff_const_mul n a f

lemma coeff_fun_sum {ι : Type*} (s : Finset ι) (n : ℤ) (f : ι → ℂ → ℂ) :
    coeff n (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, coeff n (f i) := by
  simpa only [← Finset.sum_apply] using map_sum (coeff n) f s

lemma coeff_const (n : ℤ) (a : ℂ) : coeff n (fun _ => a) = if n = 0 then a else 0 := by
  rcases lt_trichotomy n 0 with h|rfl|h
  · rw [coeff_negative analyticAt_const h, _root_.ite_eq_right h.ne]
  · rw [coeff_zero analyticAt_const, _root_.ite_eq_left rfl]
  · rw [_root_.ite_eq_right h.ne']
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = ↑(k+1) := ⟨(n-1).toNat, by omega⟩
    rw [coeff_nat _ analyticAt_const]
    simp [iteratedDeriv_const]

lemma coeff_term (n m : ℤ) (a : ℂ) :
    coeff n (fun z => z ^ m * a) = if m = n then a else 0 := by
  rw [coeff_shift n m (fun _ => a), coeff_const]
  simp [sub_eq_zero, eq_comm]

/-- Meromorphic germ with modes below n vanishing; not imposing value at zero. -/
@[expose] def Starts (n : ℤ) (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] fun z => z ^ n * g z

variable {m : ℤ}

lemma meromorphicAt_iff : MeromorphicAt f 0 ↔ ∃ n, Starts n f := by
  simp only [Starts, MeromorphicAt.iff_eventuallyEq_zpow_smul_analyticAt, sub_zero,
    smul_eq_mul, Filter.EventuallyEq]

lemma Starts.meromorphicAt (h : Starts n f) : MeromorphicAt f 0 :=
  meromorphicAt_iff.mpr ⟨_,h⟩

lemma Starts.congr (h : Starts n f) (he : f =ᶠ[𝓝[≠] 0] g) : Starts n g := by
  obtain ⟨_, ha, hh⟩ := h; exact ⟨_, ha, he.symm.trans hh⟩

lemma starts_term (n : ℤ) (a : ℂ) : Starts n (fun z => z ^ n * a) :=
  ⟨_, analyticAt_const, .rfl⟩

lemma starts_zpow (n : ℤ) : Starts n (fun z => z ^ n) := by simpa using starts_term n 1

lemma starts_zero (n : ℤ) : Starts n 0 := by simpa using! starts_term n 0

lemma starts_holo (h : AnalyticAt ℂ f 0) : Starts 0 f :=
  ⟨_, h, by simp⟩

lemma Starts.weaken (h : Starts n f) (hmn : m ≤ n) : Starts m f := by
  obtain ⟨f,ha,he⟩ := h
  refine ⟨fun z => z ^ (n-m).toNat * f z, by fun_prop, ?_⟩

  refine he.trans ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hz, show m + ↑(n-m).toNat = n by omega]

lemma Starts.coeff_eq_zero (h : Starts n f) (hmn : m < n) : coeff m f = 0 := by
  obtain ⟨_,ha,he⟩ := h
  rw [coeff_congr _ he, coeff_shift, coeff_negative ha (sub_neg.mpr hmn)]

lemma leading (h : MeromorphicAt f 0) (hne : ¬ f =ᶠ[𝓝[≠] 0] 0) :
    ∃ n : ℤ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
      (f =ᶠ[𝓝[≠] 0] fun z => z ^ n * g z) ∧ coeff n f = g 0 := by
  obtain ⟨n,g,ha,he⟩ := meromorphicAt_iff.mp h
  have hg : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
    intro hh
    apply hne
    filter_upwards [he, hh.filter_mono nhdsWithin_le_nhds] with z he hz
    simpa [hz] using he
  obtain ⟨m,g',ha',hne',he'⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hg
  have H : f =ᶠ[𝓝[≠] 0] fun z => z ^ (n + (m:ℤ)) * g' z := by
    filter_upwards [self_mem_nhdsWithin, he, he'.filter_mono nhdsWithin_le_nhds] with
      z (hz : z ≠ 0) he he'
    simp [he, he', zpow_add₀ hz, mul_assoc]

  exact ⟨_,_,ha',hne',H,by rw [coeff_congr _ H, coeff_shift, sub_self, coeff_zero ha']⟩

lemma starts_iff : Starts n f ↔ MeromorphicAt f 0 ∧ ∀ k < n, coeff k f = 0 := by
  refine ⟨fun h => ⟨h.meromorphicAt,fun _ => h.coeff_eq_zero⟩, ?_⟩
  rintro ⟨h,hc⟩
  by_cases he : f =ᶠ[𝓝[≠] 0] 0
  · exact (starts_zero _).congr he.symm
  obtain ⟨m,_,ha,hne,he,hg⟩ := leading h he
  have hle : n ≤ m := not_lt.mp fun h => hne (hg.symm.trans (hc m h))
  exact Starts.weaken ⟨_,ha,he⟩ hle

lemma Starts.add (hf : Starts n f) (hg : Starts n g) : Starts n (f+g) :=
  starts_iff.mpr ⟨hf.meromorphicAt.add hg.meromorphicAt,
    fun k hk => by rw [map_add, hf.coeff_eq_zero hk, hg.coeff_eq_zero hk, zero_add]⟩

lemma Starts.neg (hf : Starts n f) : Starts n (-f) :=
  starts_iff.mpr ⟨hf.meromorphicAt.neg,
    fun k hk => by rw [map_neg, hf.coeff_eq_zero hk, neg_zero]⟩

lemma Starts.sub (hf : Starts n f) (hg : Starts n g) : Starts n (f-g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Starts.mul (hf : Starts n f) (hg : Starts m g) : Starts (n+m) (f*g) := by
  obtain ⟨_,ha,he⟩ := hf
  obtain ⟨_,ha',he'⟩ := hg
  refine ⟨_, ha.mul ha', ?_⟩
  filter_upwards [self_mem_nhdsWithin, he, he'] with z (hz : z ≠ 0) he he'
  simp only [Pi.mul_apply, he, he', zpow_add₀ hz]
  ring

lemma Starts.smul (a : ℂ) (hf : Starts n f) : Starts n (a • f) :=
  starts_iff.mpr ⟨hf.meromorphicAt.const_smul a,
    fun k hk => by rw [map_smul, hf.coeff_eq_zero hk, smul_zero]⟩

lemma Starts.sum {ι : Type*} {f : ι → ℂ → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Starts n (f i)) : Starts n (∑ i ∈ s, f i) :=
  Finset.sum_induction f _ (fun _ _ => Starts.add) (starts_zero n) h

lemma starts_zero_iff :
    Starts 0 f ↔ ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] g := by
  simp [Starts]

lemma Starts.coeff_ext {f g : ℂ → ℂ} (h : Starts n (f-g)) (hmn : m<n) :
    coeff m f = coeff m g := by
  rw [← sub_eq_zero, ← map_sub]; exact h.coeff_eq_zero hmn

lemma Starts.upgrade (h : Starts n f)
    (hc : ∀ k ∈ Finset.Ico n m, coeff k f = 0) : Starts m f := by
  rw [starts_iff]
  refine ⟨h.meromorphicAt, fun k hk => ?_⟩
  rcases lt_or_ge k n with hh|hh
  · exact h.coeff_eq_zero hh
  · exact hc k (Finset.mem_Ico.mpr ⟨hh,hk⟩)

lemma Starts.global (h : Starts n f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ z : ℂ, z ≠ 0 → f z = z ^ n * g z := by
  classical
  obtain ⟨g,ha,he⟩ := h
  refine ⟨fun z => if z = 0 then g 0 else (z^n)⁻¹ * f z, ha.congr ?_, ?_⟩
  · filter_upwards [eventually_nhdsWithin_iff.mp he] with z hz
    by_cases h : z = 0
    · simp [h]
    · simp [h, hz h, inv_mul_cancel_left₀ (zpow_ne_zero n h)]
  · intro z hz
    simp [hz, mul_inv_cancel_left₀ (zpow_ne_zero n hz)]

lemma Starts.norm_le (h : Starts n f) (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → AnalyticAt ℂ f z)
    {B : ℝ} (hbound : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B)
    (z : ℂ) (hz : z ≠ 0) (hle : ‖z‖ ≤ R) :
    ‖f z‖ ≤ (‖z‖ / R) ^ n * B := by
  obtain ⟨g,ha,he⟩ := h.global
  rw [he z hz, norm_mul, norm_zpow, div_zpow, div_eq_mul_inv, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.closedBall 0 R)
    Metric.isBounded_closedBall ?_ ?_ (subset_closure (by simpa))
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.isClosed_closedBall.closure_eq]
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    by_cases h : w = 0
    · exact h.symm ▸ ha.differentiableAt
    · refine (((hf w h (by simpa using hw)).differentiableAt.div
        (differentiableAt_id.zpow (Or.inl h)) (zpow_ne_zero n h)).congr_of_eventuallyEq ?_)
      filter_upwards [eventually_ne_nhds h] with u hu
      simp [he u hu, mul_div_cancel_left₀ _ (zpow_ne_zero n hu)]
  · rw [frontier_closedBall _ hR.ne']
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have h := hbound w hw
    rw [he _ (norm_pos_iff.mp (by rw [hw]; exact hR)), norm_mul, norm_zpow, hw] at h
    exact (le_inv_mul_iff₀ (by positivity : 0 < R^n)).mpr h

section Trunc
variable {ι : Type*} [Fintype ι]

/-- Partial sum polynomial with given exponent list. -/
@[expose] def poly (e : ι → ℤ) (a : ι → ℂ) (z : ℂ) : ℂ :=
  ∑ i, z ^ e i * a i

lemma coeff_poly (n : ℤ) (e : ι → ℤ) (a : ι → ℂ) :
    coeff n (poly e a) = ∑ i, if e i = n then a i else 0 := by
  unfold poly; rw [coeff_fun_sum]; simp_rw [coeff_term]

lemma coeff_poly_apply {e : ι → ℤ} (he : Function.Injective e) (a : ι → ℂ) (i : ι) :
    coeff (e i) (poly e a) = a i := by
  classical
  simp [coeff_poly, he.eq_iff]

lemma poly_sum (e : ι → ℤ) (a : ι → ℂ) :
    poly e a = ∑ i, fun z => z ^ e i * a i := by ext; simp [poly]

lemma starts_poly (e : ι → ℤ) (a : ι → ℂ) (hle : ∀ i, n ≤ e i) : Starts n (poly e a) := by
  rw [poly_sum]
  exact Starts.sum (s := Finset.univ)
    (fun i _ => (starts_term _ _).weaken (hle i))

lemma analyticAt_poly (e : ι → ℤ) (a : ι → ℂ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (poly e a) z := by
  unfold poly
  exact Finset.analyticAt_fun_sum (f := fun i z => z ^ e i * a i) _
    (fun i _ => (analyticAt_id.zpow (n := e i) hz).mul analyticAt_const)

lemma coeff_mul_poly (n : ℤ) (f : ℂ → ℂ) (e : ι → ℤ) (a : ι → ℂ) :
    coeff n (f * poly e a) = ∑ i, coeff (n-e i) f * a i := by
  have h : f * poly e a = fun z => ∑ i, (z ^ e i * f z) * a i := by

    ext z
    simp only [Pi.mul_apply, poly, Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  rw [h, coeff_fun_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_const _ (fun z => z ^ e i * f z), coeff_shift]

lemma Starts.tail {e : ι → ℤ} (he : Function.Injective e)
    (h : Starts n f) (hc : ∀ k, n ≤ k → k < m → ∃ i, e i = k) :
    Starts m (f - poly e (fun i => coeff (e i) f)) := by
  rw [poly_sum]
  have h' := Starts.sum (n := n) (s := Finset.univ) (f := fun i z => z ^ e i * coeff (e i) f)
    (fun i _ => by
      rcases lt_or_ge (e i) n with hh|hh
      · simpa [h.coeff_eq_zero hh] using! starts_zero n
      · exact (starts_term _ _).weaken hh)
  refine (h.sub h').upgrade ?_
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
  obtain ⟨i,rfl⟩ := hc _ hl hu
  rw [map_sub, sub_eq_zero]
  simpa only [poly_sum] using (coeff_poly_apply he (fun j => coeff (e j) f) i).symm

lemma Starts.convolve {e : ι → ℤ} (he : Function.Injective e)
    (hf : Starts n f) (hg : Starts m g) (k : ℤ)
    (hc : ∀ i, m ≤ i → i ≤ k-n → ∃ j, e j = i) :
    coeff k (f*g) = ∑ i, coeff (k-e i) f * coeff (e i) g := by
  rw [← coeff_mul_poly _ _ _ (fun i => coeff (e i) g)]

  refine Starts.coeff_ext (n := n + (k+1-n)) ?_ (by omega)
  rw [← mul_sub]
  exact hf.mul (hg.tail he fun i a b => hc i a (by omega))

lemma norm_tail {e : ι → ℤ} (he : Function.Injective e)
    (h : Starts n f) (hc : ∀ k, n ≤ k → k < m → ∃ i, e i = k) (hR : 0 < R)
    (hf : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → AnalyticAt ℂ f z)
    {B : ℝ} (hbound : ∀ z, ‖z‖ = R → ‖f z‖ ≤ B)
    (z : ℂ) (hz : z ≠ 0) (hle : ‖z‖ ≤ R) :
    ‖f z - poly e (fun i => coeff (e i) f) z‖ ≤
      (‖z‖ / R) ^ m * ((1 + Fintype.card ι) * B) := by
  refine (h.tail he hc).norm_le hR (fun z hz h' =>
    (hf z hz h').sub (analyticAt_poly _ _ hz)) ?_ z hz hle
  intro w hw
  rw [Pi.sub_apply, add_mul, one_mul]
  refine (norm_sub_le ..).trans (add_le_add (hbound w hw) ?_)
  rw [poly, ← Finset.card_univ]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ (fun i _ => ?_)
  rw [norm_mul, norm_zpow, hw]
  refine (mul_le_mul_of_nonneg_left (norm_coeff_le (e i) hR hf hbound) (by positivity)).trans ?_
  rw [zpow_neg, mul_inv_cancel_left₀ (by positivity : R ^ e i ≠ 0)]

end Trunc

lemma coeff_deriv_holo (h : AnalyticAt ℂ f 0) (n : ℤ) :
    coeff n (deriv f) = ((n : ℂ) + 1) * coeff (n+1) f := by
  rcases lt_or_ge n 0 with hn|hn
  · rw [coeff_negative h.deriv hn]
    by_cases e : n = -1
    · simp [e]
    · rw [coeff_negative h (by omega), mul_zero]
  · obtain ⟨n,rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [coeff_nat n h.deriv, show (n:ℤ)+1 = ↑(n+1) by simp, coeff_nat _ h,
      iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp

lemma coeff_deriv (h : MeromorphicAt f 0) (n : ℤ) :
    coeff n (deriv f) = ((n : ℂ) + 1) * coeff (n+1) f := by
  obtain ⟨m,g,ha,he⟩ := meromorphicAt_iff.mp h
  have H : deriv f =ᶠ[𝓝[≠] 0]
      (fun z : ℂ => (m:ℂ) * (z ^ (m-1) * g z)) + (fun z => z ^ m * deriv g z) := by
    apply he.nhdsNE_deriv.trans
    filter_upwards [self_mem_nhdsWithin, ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
      with z (hz : z ≠ 0) ha
    rw [deriv_fun_mul, deriv_zpow]
    · simp [mul_assoc]
    · exact differentiableAt_id.zpow (Or.inl hz)
    · exact ha.differentiableAt

  rw [coeff_congr _ H, map_add, coeff_const_mul _ _ (fun z => z ^ (m-1) * g z),
    coeff_shift, coeff_shift n m (deriv g), coeff_deriv_holo ha,
    coeff_congr _ he, coeff_shift, show n - (m - 1) = n - m + 1 by omega,
    show n + 1 - m = n - m + 1 by omega]
  push_cast
  ring

lemma Starts.deriv (h : Starts n f) : Starts (n-1) (deriv f) :=
  starts_iff.mpr ⟨h.meromorphicAt.deriv, fun k hk => by
    rw [coeff_deriv h.meromorphicAt, h.coeff_eq_zero (by omega), mul_zero]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent
