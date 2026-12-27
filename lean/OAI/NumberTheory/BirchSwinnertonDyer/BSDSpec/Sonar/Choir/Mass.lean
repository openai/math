module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir.Readings


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir

open Set MeasureTheory Filter
open scoped Topology

variable {T H : ℝ}

theorem span_height {θ : ℝ} (hθ : θ ∈ Ioc (0:ℝ) 1) :
    ∀ᶠ T : ℝ in atTop, T ^ θ ∈ Icc (Real.log T) T := by
  filter_upwards [eventually_ge_atTop 1, (isLittleO_log_rpow_atTop hθ.1).bound one_pos]
    with T hT b
  rw [one_mul, Real.norm_of_nonneg (Real.log_nonneg hT),
    Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hT) θ)] at b
  exact ⟨b, (Real.rpow_le_rpow_of_exponent_le hT hθ.2).trans (Real.rpow_one _).le⟩

section
open ProbabilityTheory

theorem ae_ord : ∀ᵐ y ∂ordinates T H, y ∈ Icc T (T+H) :=
  ae_cond_mem measurableSet_Icc

theorem prob_ord (T : ℝ) (hH : 0 < H) : IsProbabilityMeasure (ordinates T H) :=
  cond_isProbabilityMeasure_of_finite (by simp [hH]) measure_Icc_lt_top.ne

instance : IsFiniteMeasure (ordinates T H) := by unfold ordinates; infer_instance

theorem prob_ord_apply (hH : 0 < H) (A : Set ℝ) :
    (ordinates T H).real A = H⁻¹ * volume.real (Icc T (T+H) ∩ A) := by
  rw [ordinates, Measure.real, cond_apply measurableSet_Icc]
  simp [Measure.real, hH.le]

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

theorem int_ord (cf : Continuous f) : Integrable f (ordinates T H) := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := T) (b := T+H)).exists_bound_of_continuousOn cf.continuousOn
  exact .of_bound cf.aestronglyMeasurable C (ae_ord.mono hc)

theorem integral_ord [NormedSpace ℝ E] (hH : 0 < H) :
    (∫ y, f y ∂ordinates T H) = H⁻¹ • (∫ y in T..T+H, f y) := by
  rw [ordinates, ProbabilityTheory.cond, integral_smul_measure,
    intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  simp [hH.le]

end

structure Cloud (ρ : ℂ → ℂ) : Prop where
  discrete : ∀ E : Set ℂ, IsCompact E → (E ∩ Function.support ρ).Finite
  left : ∀ z, ρ z ≠ 0 → z.re ≤ 0
  disk : ∃ C : ℝ, 0 ≤ C ∧ ∀ y R : ℝ, 1 + Real.log (2+|y|) ≤ R →
      ∀ S : Finset ℂ, (∀ z ∈ S, dist z (Complex.I*y) ≤ R) →
        ∑ z ∈ S, ‖ρ z‖ ≤ C * R^2

def hit (r : ℝ) (z : ℂ) : Set ℝ := {y | dist z (Complex.I*y) ≤ r}

theorem meas_hit (r : ℝ) (z : ℂ) : MeasurableSet (hit r z) :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

section

variable {r M y : ℝ} {z : ℂ}

private theorem length_hit (hr : 0 < r) :
    volume.real (Icc T (T+H) ∩ hit r z) ≤ 2*r := by
  have sub : hit r z ⊆ Icc (z.im-r) (z.im+r) := by
    intro x hx
    have h : |z.im-x| ≤ r := by
      have hn : ‖z - Complex.I*x‖ ≤ r := by rw [← dist_eq_norm]; exact hx
      simpa using (Complex.abs_im_le_norm _).trans hn
    rw [abs_le] at h
    constructor <;> linarith
  exact (measureReal_mono (inter_subset_right.trans sub) measure_Icc_lt_top.ne).trans (by
    rw [Real.volume_real_Icc_of_le (by linarith)]; linarith)


private theorem length_big (hy : y ∈ Icc T (T+H)) (hM : 0 < M) (hm : M ≤ H)
    (hh : y ∈ hit M z) :
    M ≤ volume.real (Icc T (T+H) ∩ hit (2*M) z) := by
  have sub : Icc (y-M) (y+M) ⊆ hit (2*M) z := by
    rintro x ⟨l,r⟩
    rw [two_mul]
    refine (dist_triangle z (Complex.I*y) _).trans (add_le_add hh ?_)
    rw [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  refine le_trans ?_ (measureReal_mono (inter_subset_inter_right _ sub)
    ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne)
  obtain ⟨l,r⟩ := hy
  have : M ≤ min (T+H) (y+M) - max T (y-M) := by
    rw [le_sub_comm, max_le_iff]
    constructor <;> rw [le_sub_iff_add_le, le_min_iff] <;> constructor <;> linarith
  rwa [Icc_inter_Icc, Real.volume_real_Icc_of_le (by linarith)]


private theorem chance (hr : 0 < r) (hrm : r ≤ M) (hm : M ≤ H) :
    (ordinates T H).real (hit r z) ≤ (2*r/M) * (ordinates T H).real (hit (2*M) z) := by
  have hM := hr.trans_le hrm
  have hH := hM.trans_le hm
  rw [prob_ord_apply hH, prob_ord_apply hH, mul_left_comm (2*r/M)]
  gcongr
  rcases eq_empty_or_nonempty (Icc T (T+H) ∩ hit r z) with he | ⟨y,hy,hh⟩
  · rw [he,measureReal_empty]
    positivity
  · change dist z (Complex.I*y) ≤ r at hh
    grw [← length_big hy hM hm (hh.trans hrm)]
    rw [div_mul_cancel₀ _ hM.ne']
    exact length_hit hr

end

def mass (ρ : ℂ → ℂ) (r : ℝ) (S : Finset ℂ) (y : ℝ) : ℝ :=
  ∑ z ∈ S, (hit r z).indicator (fun _ => ‖ρ z‖) y

section

variable {ρ : ℂ → ℂ} {r M : ℝ} {S : Finset ℂ}

theorem mass_nonneg (y : ℝ) : 0 ≤ mass ρ r S y :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem mass_meas : Measurable (mass ρ r S) :=
  Finset.measurable_fun_sum S fun z _ => measurable_const.indicator (meas_hit _ z)

theorem mass_int : Integrable (mass ρ r S) (ordinates T H) :=
  integrable_finsetSum S fun _ _ => (integrable_const _).indicator (meas_hit ..)


private theorem mass_avg :
    (∫ y, mass ρ r S y ∂ordinates T H) = ∑ z ∈ S, (ordinates T H).real (hit r z) * ‖ρ z‖ := by
  unfold mass
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [integral_indicator_const _ (meas_hit r z), smul_eq_mul]
  · exact fun _ _ => (integrable_const _).indicator (meas_hit ..)

private theorem mass_avg_cmp (hr : 0 < r) (hrm : r ≤ M) (hm : M ≤ H) :
    (∫ y, mass ρ r S y ∂ordinates T H) ≤
      (2*r/M) * (∫ y, mass ρ (2*M) S y ∂ordinates T H) := by
  rw [mass_avg, mass_avg, Finset.mul_sum]
  refine Finset.sum_le_sum (fun z _ => ?_)
  rw [← mul_assoc]
  gcongr
  exact chance hr hrm hm

theorem mass_eq (y : ℝ) :
    mass ρ r S y = ∑ z ∈ S with dist z (Complex.I*y) ≤ r, ‖ρ z‖ := by
  rw [mass, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun z _ => by simp [indicator, hit])

theorem mass_mono {S' : Finset ℂ} {y : ℝ}
    (h : ∀ z ∈ S, ρ z ≠ 0 → y ∈ hit r z → z ∈ S') :
    mass ρ r S y ≤ mass ρ r S' y := by
  let f (z : ℂ) := (hit r z).indicator (fun _ => ‖ρ z‖) y
  have eq : ∑ z ∈ S ∩ S', f z = mass ρ r S y := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro z hz hn
    by_cases hy : y ∈ hit r z
    · have hzero : ρ z = 0 :=
        not_not.mp fun hne => hn (Finset.mem_inter.mpr ⟨hz,h z hz hne hy⟩)
      simp [f, hy, hzero]
    · exact indicator_of_notMem hy _
  rw [← eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)

theorem Cloud.capture (hc : Cloud ρ) (r a b : ℝ) :
    ∃ S : Finset ℂ, ∀ y ∈ Icc a b, ∀ z, ρ z ≠ 0 → dist z (Complex.I*y) ≤ r → z ∈ S := by
  have fin := hc.discrete _ (isCompact_closedBall (Complex.I*a) (r+(b-a)))
  refine ⟨fin.toFinset, fun y hy z hz h => fin.mem_toFinset.mpr ⟨?_,hz⟩⟩
  refine (dist_triangle z (Complex.I*y) _).trans (add_le_add h ?_)
  rw [dist_eq_norm, ← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  gcongr
  exact hy.2

theorem Cloud.all_mass (hc : Cloud ρ) (r a b : ℝ) :
    ∃ S : Finset ℂ, ∀ y ∈ Icc a b, ∀ F, mass ρ r F y ≤ mass ρ r S y := by
  obtain ⟨S,u⟩ := hc.capture r a b
  exact ⟨S, fun y hy _ => mass_mono (fun z _ => u y hy z)⟩

end

def Bounds (ρ : ℂ → ℂ) (T H M C : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ S : Finset ℂ,
    (∀ y ∈ Icc T (T+H), mass ρ r S y ≤ C * (M+r)^2) ∧
    (∫ y, mass ρ r S y ∂ordinates T H) ≤ C * r * (M+r)

variable {ρ : ℂ → ℂ}

private theorem avg_of_pointwise {M C : ℝ} (hM : 0 < M) (hm : M ≤ H) (hC : 0 ≤ C)
    (h : ∀ r : ℝ, 0 < r → ∀ S, ∀ y ∈ Icc T (T+H), mass ρ r S y ≤ C * (M+r)^2) :
    Bounds ρ T H M (18*C) := by
  intro r hr S
  constructor
  · intro y hy
    grw [h r hr S y hy]
    gcongr
    linarith
  have := prob_ord T (hM.trans_le hm)
  have u (t : ℝ) (ht : 0 < t) :
      (∫ y, mass ρ t S y ∂ordinates T H) ≤ C * (M+t)^2 := by
    simpa using integral_mono_ae mass_int (integrable_const _) (ae_ord.mono (h t ht S))
  rcases le_total r M with hle|hle
  · grw [mass_avg_cmp hr hle hm, u _ (by positivity)]
    calc
      _ = 18*C*r*M := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · grw [u r hr]
    rw [sq, ← mul_assoc, mul_comm 18, mul_assoc C 18]
    gcongr
    linarith

private theorem log_le {y : ℝ} (hT : 4 ≤ T) (hy : y ∈ Icc T (T+H)) (hH : H ≤ T) :
    Real.log (2+|y|) ≤ 2 * Real.log T := by
  rw [abs_of_nonneg (by linarith [hy.1])]
  have h : 2+y ≤ T^2 := by nlinarith [hy.2]
  simpa [Real.log_pow] using Real.log_le_log (by linarith [hy.1]) h

/-- Disk mass: averaged and pointwise. -/
theorem Cloud.bounds (hc : Cloud ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T in atTop,
      ∀ H ∈ Icc (Real.log T) T, Bounds ρ T H (Real.log T) C := by
  obtain ⟨C,hC,u⟩ := hc.disk
  refine ⟨18*(C*3^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with T hT hM
  intro H hH
  refine avg_of_pointwise (zero_lt_one.trans_le hM) hH.1 (by positivity) ?_
  intro r hr S y hy
  rw [mass_eq, mul_assoc, ← mul_pow]
  refine u y _ ?_ _ (fun z hz => (Finset.mem_filter.mp hz).2.trans ?_)
  · linarith [log_le hT hy hH.2]
  · linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Choir
