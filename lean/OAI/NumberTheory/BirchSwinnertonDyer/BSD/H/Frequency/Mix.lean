module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency.Nu
import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F]
 [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
 {t : ℝ}


/-! A common mixing space gives uniform domination and the limit as t→∞. -/

def g (x : ℝ) : ℝ := x^2 * Real.exp (-(1/2)*x^2)

/-- Discretization for mesh h. -/
def up (h x : ℝ) : ℝ := ⌈x/h⌉₊ * h

def w (h : ℝ) : ℝ := ∫ x, g (up h x) ∂posVol

variable {h : ℝ}

lemma up_bounds (hh : 0 < h) {x : ℝ} (hx : 0 < x) :
    x ≤ up h x ∧ up h x ≤ x + h :=
  ⟨(div_le_iff₀ hh).mp (Nat.le_ceil _),
    calc
      _ ≤ (x/h + 1)*h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hh.le
      _ = _ := by field_simp⟩

lemma g_nonneg (x) : 0 ≤ g x := by unfold g; positivity

lemma g_bound {x y} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖g y‖ ≤ 4 * Real.exp (-(1/4)*x^2) := by
  have H := Real.add_one_le_exp (y^2/4)
  rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg _)]
  calc
    _ ≤ (4 * Real.exp (y^2/4)) * Real.exp (-(1/2)*y^2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 4 * Real.exp (-(1/4)*y^2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      simp only [neg_mul]
      gcongr

lemma g_up_bound (hh : 0 < h) : ∀ᵐ x ∂posVol,
    ‖g (up h x)‖ ≤ 4 * Real.exp (-(1/4)*x^2) :=
  posVol_ae.mono fun _ hx => g_bound hx.le (up_bounds hh hx).1

lemma int_four : Integrable (fun x => 4 * Real.exp (-(1/4)*x^2)) posVol :=
  ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 4).restrict

lemma g_cont : Continuous g := by unfold g; fun_prop

lemma g_up_meas {X : Type} [MeasurableSpace X] {f r : X → ℝ}
    (hf : Measurable f) (hr : Measurable r) : Measurable (fun x => g (up (r x) (f x))) := by
  have H : Monotone (fun x : ℝ => (⌈x⌉₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.ceil_mono h)
  exact g_cont.measurable.comp ((H.measurable.comp (hf.div hr)).mul hr)

lemma g_up_int (hh : 0 < h) : Integrable (fun x => g (up h x)) posVol :=
  int_four.mono' (g_up_meas measurable_id measurable_const).aestronglyMeasurable (g_up_bound hh)

lemma w_meas : Measurable w := by
  unfold w
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (g_up_meas measurable_snd measurable_fst).stronglyMeasurable

lemma w_bound : ∃ C : ℝ, ∀ h, 0 < h → ‖w h‖ ≤ C :=
  ⟨_, fun _ hh => norm_integral_le_of_norm_le int_four (g_up_bound hh)⟩

lemma w_limit : Tendsto w (𝓝[>] 0) (𝓝 (zed ℝ / 2)) := by
  rw [← rg_mean]
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  change Tendsto (fun h => ∫ x, g (up h x) ∂posVol) _ (𝓝 (∫ x, g x ∂posVol))
  refine tendsto_integral_filter_of_dominated_convergence _
    (hp.mono fun _ hh => (g_up_int hh).1) (hp.mono fun _ => g_up_bound) int_four ?_
  filter_upwards [posVol_ae] with x hx
  refine g_cont.continuousAt.tendsto.comp (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ?_ (hp.mono fun _ hh => (up_bounds hh hx).1)
    (hp.mono fun _ hh => (up_bounds hh hx).2))
  simpa using ((show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add x)

lemma w_sum (hh : 0 < h) :
    HasSum (fun n : ℕ => h * g ((n+1)*h)) (w h) := by
  let s (n : ℕ) := Set.Ioc ((n:ℝ)*h) ((n+1)*h)
  have hm (n) (x) : x ∈ s n ↔ ⌈x/h⌉₊ = n+1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    simp [s, lt_div_iff₀ hh, div_le_iff₀ hh]
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro m n hne
    refine Set.disjoint_left.mpr fun x hx hy => hne ?_
    exact Nat.succ.inj (((hm _ _).mp hx).symm.trans ((hm _ _).mp hy))
  have hu : ⋃ n, s n = Set.Ioi 0 := by
    ext x
    rw [Set.mem_iUnion, Set.mem_Ioi]
    simp_rw [hm]
    rw [← div_pos_iff_of_pos_right hh, ← Nat.ceil_pos]
    cases ⌈x/h⌉₊ <;> simp
  have H : IntegrableOn (fun x => g (up h x)) (⋃ n, s n) := hu.symm ▸ g_up_int hh
  have S := hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hd H
  rw [hu] at S
  refine S.congr_fun fun n => ?_
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => g ((n+1)*h)) ?_,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc]
  · ring_nf; simp [hh.le, mul_comm]
  intro x hx
  simp [up, (hm _ _).mp hx]

lemma w_pos (hh : 0 < h) : 0 < w h := by
  rw [← (w_sum hh).tsum_eq]
  exact (w_sum hh).summable.tsum_pos (fun _ => mul_nonneg hh.le (g_nonneg _)) 0
    (by unfold g; positivity)

/-- Transport differential dr for r = a/y. -/
lemma ray_transport {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r, f r ∂ray) =
      ∫⁻ y, ENNReal.ofReal (g (a/y) / y) * f (a/y) ∂posVol := by
  let s := Set.Ioi (0:ℝ)
  have hd (x) (hx : x ∈ s) : HasDerivWithinAt (fun y => a/y) (-a/x^2) s x := by
    simpa using! ((hasDerivAt_const x a).div (hasDerivAt_id' x)
      (ne_of_gt hx)).hasDerivWithinAt (s := s)
  have hi : (fun y => a/y) '' s = s :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx => div_pos ha hx)
      (fun x hx => ⟨a/x, div_pos ha hx, div_div_cancel₀ ha.ne'⟩)
  have hanti : AntitoneOn (fun y => a/y) s :=
    fun _ hx _ _ h => div_le_div_of_nonneg_left ha.le hx h
  rw [ray_eq, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  subst s
  conv_lhs =>
    unfold posVol
    rw [← hi, lintegral_image_eq_lintegral_deriv_mul_of_antitoneOn measurableSet_Ioi hd hanti]
  apply lintegral_congr_ae
  filter_upwards [posVol_ae] with y hy
  rw [neg_div, neg_neg, Pi.mul_apply, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  unfold g
  ring_nf

def dens (t : ℝ) (n : ℕ) (p : ℝ × E) : ℝ :=
  g ((coeff t n)⁻¹ / p.1) / p.1

lemma slice_mix (ht : 0 < t) (n : ℕ) :
    (slice t n : Measure E) =
      (space.withDensity fun p => ENNReal.ofReal (dens t n p)).map emit := by
  suffices ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ q, f q ∂slice t n) = ∫⁻ q, f q
        ∂((space.withDensity fun p => ENNReal.ofReal (dens t n p)).map emit) by
    ext s hs
    simpa [lintegral_indicator hs] using this (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  intro f hf
  rw [slice_eq_map, packet_eq_map, space_eq, lintegral_map hf (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), lintegral_prod _ (by fun_prop),
    lintegral_map hf (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by unfold dens g; fun_prop) (by fun_prop),
    lintegral_prod _ (Measurable.aemeasurable (Measurable.mul (by unfold dens g; fun_prop) (by fun_prop)))]
  have hc := coeff_pos ht n
  rw [ray_transport (inv_pos.mpr hc) (by fun_prop)]
  refine lintegral_congr fun y => ?_
  have H : coeff t n * ((coeff t n)⁻¹ / y) = y⁻¹ := by
    rw [← mul_div_assoc, mul_inv_cancel₀ hc.ne', one_div]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp [smul_smul, H, emit, dens]

def weight (t : ℝ) (p : ℝ × E) : ℝ := 2 * w (t*p.1)⁻¹

omit [BorelSpace E] in
lemma space_ae : ∀ᵐ p : ℝ × E ∂space, 0 < p.1 := by
  have : IsFiniteMeasure (coordinateGaussian : Measure E) := by
    unfold coordinateGaussian mapOrZero
    split
    · rename_i h
      rw [Measure.mapₗ_mk_apply_of_aemeasurable h]
      infer_instance
    · infer_instance
  exact Measure.quasiMeasurePreserving_fst.ae posVol_ae

lemma nu_mix [Nontrivial E] (ht : 0 < t) : (nu t : Measure E) =
    (space.withDensity fun p => ENNReal.ofReal (weight t p)).map emit := by
  rw [nu_eq, funext (slice_mix ht), ← Measure.map_sum (by fun_prop), ← Measure.map_smul _ (f := emit (E := E)) (by fun_prop)]
  congr 1
  refine density_sum (by positivity) (fun n => by unfold dens g; fun_prop) ?_
  filter_upwards [space_ae] with p hp
  refine ⟨fun _ => div_nonneg (g_nonneg _) hp.le, ?_⟩
  refine ((w_sum (by positivity : 0 < (t*p.1)⁻¹)).mul_left 2).congr_fun fun n => ?_
  rw [dens, show (coeff t n)⁻¹ / p.1 = (n+1)*(t*p.1)⁻¹ by unfold coeff; field_simp]
  field_simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma weight_meas : Measurable (weight t : ℝ × E → ℝ) :=
  measurable_const.mul (w_meas.comp (by fun_prop))

omit [BorelSpace E] in
lemma weight_pos (ht : 0 < t) : ∀ᵐ p : ℝ × E ∂space, 0 < weight t p :=
  space_ae.mono fun _ hp => mul_pos (by norm_num) (w_pos (by positivity))

lemma ae_nu_impl [Nontrivial E] (ht : 0 < t) :
    ae (nu t : Measure E) = ae volume := by
  have hz : 0 < zed ℝ := zed_pos
  rw [← ae_Lam_impl, Lam_eq, nu_mix ht, ← Measure.map_smul _ (f := emit (E := E)) (by fun_prop)]
  apply le_antisymm
  all_goals
    rw [Measure.ae_le_iff_absolutelyContinuous]
    apply Measure.AbsolutelyContinuous.map _ (by fun_prop)
    rw [← Measure.ae_le_iff_absolutelyContinuous, density_ae weight_meas (weight_pos ht),
      ← withDensity_const, density_ae measurable_const (.of_forall fun _ => hz)]

omit [BorelSpace E] in
lemma weight_bound : ∃ C : ℝ, ∀ t, 0 < t →
    ∀ᵐ p : ℝ × E ∂space, ‖weight t p‖ ≤ C := by
  obtain ⟨C,hC⟩ := w_bound
  refine ⟨2*C, fun t ht => space_ae.mono fun p hp => ?_⟩
  rw [weight, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (by norm_num)

lemma nu_bound_impl : ∃ C : ℝ≥0, ∀ t, (nu t : Measure E) ≤ C • Lam := by
  obtain ⟨C,hC⟩ := weight_bound (E := E)
  have hz : 0 < zed ℝ := zed_pos
  refine ⟨(C / zed ℝ).toNNReal, fun t => ?_⟩
  change _ ≤ ENNReal.ofReal (C / zed ℝ) • Lam
  cases subsingleton_or_nontrivial E
  · rw [nu_zero]; exact bot_le
  rcases le_or_gt t 0 with ht | ht
  · rw [nu_neg ht]; exact bot_le
  rw [nu_mix ht, Lam_eq, smul_smul, ← ENNReal.ofReal_mul' hz.le, div_mul_cancel₀ _ hz.ne',
    ← Measure.map_smul _ (f := emit (E := E)) (by fun_prop), ← withDensity_const]
  refine Measure.map_mono (withDensity_mono ?_) (by fun_prop)
  filter_upwards [hC t ht] with p hp
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hp)

lemma integrable_nu_impl (t : ℝ) {f : E → ℝ} (hf : Integrable f Lam) :
    Integrable f (nu t) :=
  hf.smul_measure_nnreal.mono_measure (nu_bound_impl.choose_spec t)

lemma tendsto_nu_impl {f : E → ℝ} (hf : Integrable f Lam) :
    Tendsto (fun t => ∫ x, f x ∂nu t) atTop (𝓝 (∫ x, f x ∂Lam)) := by
  cases subsingleton_or_nontrivial E
  · simp [nu_zero, Lam_zero]
  have hz : 0 < zed ℝ := zed_pos
  have hi : Integrable f (space.map emit) := by
    rwa [Lam_eq, integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top] at hf
  have hf' : Integrable (fun p => f (emit p)) space :=
    (integrable_map_measure hi.1 (by fun_prop)).mp hi
  rw [Lam_eq, integral_smul_measure, ENNReal.toReal_ofReal hz.le, smul_eq_mul,
    integral_map (by fun_prop) hi.1, ← integral_const_mul]
  refine Tendsto.congr' (f₁ := fun t => ∫ p, weight t p * f (emit p) ∂space) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hm := (integrable_nu_impl t hf).1
    rw [nu_mix ht] at hm ⊢
    rw [integral_map (by fun_prop) hm, density_int weight_meas
      ((weight_pos ht).mono fun _ hp => hp.le)]
    rfl
  obtain ⟨C,hC⟩ := weight_bound (E := E)
  apply tendsto_integral_filter_of_dominated_convergence (fun p => C * ‖f (emit p)‖)
    (.of_forall fun _ => weight_meas.aestronglyMeasurable.mul hf'.1)
    _ (hf'.norm.const_mul C)
  · filter_upwards [space_ae] with p hp
    change Tendsto (fun t => weight t p * _) _ _
    apply Tendsto.mul_const
    rw [show zed ℝ = 2 * (zed ℝ / 2) by ring]
    exact (w_limit.comp (tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_id.atTop_mul_const hp))).const_mul 2
  · filter_upwards [eventually_gt_atTop 0] with t ht
    filter_upwards [hC t ht] with p hp
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Frequency
