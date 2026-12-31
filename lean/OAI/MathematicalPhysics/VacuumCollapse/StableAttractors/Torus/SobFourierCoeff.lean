module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCompat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobTotal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierHaar -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWave -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobMass -- internal
import Mathlib.MeasureTheory.Integral.PeakFunction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierWeight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

-- internal

/-!
# Fourier coefficients and synthesis

Operations on absolutely convergent Fourier series. In particular, arbitrary
summable coefficients synthesize to a continuous periodic function with
those coefficients; and every continuous periodic function is determined
by its coefficients. We also derive pairing and product formulas for L¹
against an absolutely convergent series (no Plancherel needed).
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus

set_option autoImplicit false

open MeasureTheory Filter
open scoped Real ContDiff ComplexConjugate Topology

variable {d : ℕ} {u v : D d} {f g : X d → ℂ}

theorem norm_fc_le (f : X d → ℂ) (k : Z d) : ‖fc f k‖ ≤ ∫ x, ‖f x‖ ∂μ d := /-impl-/ by
  unfold fc; exact norm_integral_le_integral_norm _ |>.trans (by simp)

theorem slow_fc (f : X d → ℂ) : Slow (fc f) := /-impl-/ by
  refine ⟨0, ∫ x, ‖f x‖ ∂μ d, by positivity, fun k => ?_⟩
  simpa using norm_fc_le f k

theorem continuous_param_fc {P : Type*} [TopologicalSpace P] {f : P → X d → ℂ}
    (hf : Continuous (Function.uncurry f)) (k : Z d) :
    Continuous (fun p => fc (f p) k) := /-impl-/
  continuous_integral_μ (((continuous_wave_right _).comp continuous_snd).mul hf)

theorem fc_congr (h : f =ᵐ[μ d] g) : fc f = fc g := /-impl-/ by
  funext k
  exact integral_congr_ae (h.mono fun x hx => congrArg _ hx)

theorem integrable_wave_mul (hf : Integrable f (μ d)) (ξ : X d) :
    Integrable (fun x => wave ξ x * f x) (μ d) := /-impl-/ by
  exact hf.bdd_mul (continuous_wave_right _).aestronglyMeasurable
    (.of_forall fun _ => (norm_wave ..).le)

theorem fc_apply_zero (f : X d → ℂ) : fc f 0 = ∫ x, f x ∂μ d := /-impl-/ by
  simp [fc]

@[simp]
theorem fc_zero : fc (fun _ : X d => 0) = 0 := /-impl-/ by
  simp [funext_iff, fc]

theorem fc_neg (f : X d → ℂ) : fc (fun x => -f x) = -fc f := /-impl-/ by
  simp [funext_iff, fc, integral_neg]

theorem fc_add (hf : Integrable f (μ d)) (hg : Integrable g (μ d)) :
    fc (fun x => f x + g x) = fc f + fc g := /-impl-/ by
  simp [funext_iff, fc, mul_add, integral_add (integrable_wave_mul hf _) (integrable_wave_mul hg _)]

theorem fc_sub (hf : Integrable f (μ d)) (hg : Integrable g (μ d)) :
    fc (fun x => f x - g x) = fc f - fc g := /-impl-/ by
  simp [sub_eq_add_neg, fc_add hf (show Integrable (fun x => -g x) (μ d) from hg.neg), fc_neg]

theorem fc_const_mul (c : ℂ) (f : X d → ℂ) : fc (fun x => c * f x) = c • fc f := /-impl-/ by
  simp [funext_iff, fc, mul_left_comm _ c, integral_const_mul]

theorem fc_smul {R : Type*} [NormedField R] [NormedAlgebra R ℂ] (c : R) (f : X d → ℂ) :
    fc (fun x => c • f x) = c • fc f := /-impl-/ by
  funext k
  simp only [Pi.smul_apply]
  simp [Algebra.smul_def, fc_const_mul]

theorem fc_sum {ι : Type*} (t : Finset ι) {f : ι → X d → ℂ}
    (hf : ∀ i ∈ t, Integrable (f i) (μ d)) :
    fc (fun x => ∑ i ∈ t, f i x) = ∑ i ∈ t, fc (f i) := /-impl-/ by
  funext k
  simp only [Finset.sum_apply, fc, Finset.mul_sum]
  exact integral_finsetSum _ fun i hi => integrable_wave_mul (hf i hi) _

theorem fc_conj (f : X d → ℂ) : fc (fun x => conj (f x)) = conjD (fc f) := /-impl-/ by
  simp [funext_iff, fc, conjD, ← integral_conj, lat_neg, conj_wave]

theorem conjD_fcr (f : X d → ℝ) : conjD (fcr f) = fcr f := /-impl-/ by
  simp [fcr, ← fc_conj]

theorem fc_translate (hf : Per f) (a : X d) :
    fc (fun x => f (x+a)) = transD a (fc f) := /-impl-/ by
  funext k
  unfold transD fc
  have h := ((per_wave (-k)).mul hf).integral_add a
  rw [lat_neg] at h
  rw [← h, ← integral_const_mul]
  congr 1; funext x
  rw [wave_add, ← mul_assoc, mul_left_comm (wave _ a), wave_mul_neg, mul_one]

theorem fc_reflect (f : X d → ℂ) : fc (fun x => f (-x)) = fun k => fc f (-k) := /-impl-/ by
  funext k
  simp [fc, ← integral_neg_μ (fun x => wave (-lat k) x * f (-x)), wave_neg, lat_neg]

theorem fc_wave_mul (l : Z d) (f : X d → ℂ) :
    fc (fun x => wave (lat l) x * f x) = fun k => fc f (k-l) := /-impl-/ by
  simp [funext_iff, fc, ← mul_assoc, ← wave_add_left, sub_eq_add_neg,
    lat_add, lat_neg, add_comm]

theorem fc_const (z : ℂ) : fc (fun _ : X d => z) = Pi.single 0 z := /-impl-/ by
  funext k
  by_cases hk : k = 0
  · simp [hk, fc_apply_zero]
  rw [Pi.single_eq_of_ne hk]
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
  let a : X d := Pi.single i (π / k i)
  have ha : wave (lat k) a = -1 := by
    have hi' : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
    rw [wave]
    simp [a, lat, mul_div_cancel₀ _ hi', mul_comm Complex.I]
  let r := fc (fun _ : X d => z) k
  have h : r = wave (lat k) a * r :=
    congrFun (fc_translate (f := fun _ => z) (fun _ _ => rfl) a) k
  rwa [ha, neg_one_mul, self_eq_neg] at h

theorem fc_wave (k : Z d) : fc (wave (lat k)) = Pi.single k 1 := /-impl-/ by
  simpa [funext_iff, fc_const, Pi.single_apply, sub_eq_zero] using
    fc_wave_mul k (fun _ => 1)

/-! Absolute convergence and synthesis. -/

theorem norm_syn_le (hu : Summable u) (x : X d) : ‖syn u x‖ ≤ ∑' k, ‖u k‖ := /-impl-/ by
  unfold syn; simpa using norm_tsum_le_tsum_norm
    (f := fun k => wave (lat k) x * u k) (by simpa using hu.norm)

theorem summable_syn (hu : Summable u) (x : X d) :
    Summable (fun k => wave (lat k) x * u k) := /-impl-/
  .of_norm (by simpa using hu.norm)

theorem per_syn (u : D d) : Per (syn u) := /-impl-/ by
  intro x k; simp [syn, per_wave _ x k]

theorem continuous_syn (hu : Summable u) : Continuous (syn u) := /-impl-/ by
  exact continuous_tsum (fun _ => (continuous_wave_right _).mul continuous_const)
    hu.norm (fun k x => by simp)

theorem syn_zero_apply (u : D d) : syn u 0 = ∑' k, u k := /-impl-/ by
  simp [syn]

@[simp]
theorem syn_zero : syn (0 : D d) = 0 := /-impl-/ by
  simp [funext_iff, syn]

theorem syn_neg (u : D d) : syn (-u) = -syn u := /-impl-/ by
  simp [funext_iff, syn, tsum_neg]

theorem syn_add (hu : Summable u) (hv : Summable v) : syn (u+v) = syn u + syn v := /-impl-/ by
  simp [funext_iff, syn, mul_add, (summable_syn hu _).tsum_add (summable_syn hv _)]

theorem syn_sub (hu : Summable u) (hv : Summable v) : syn (u-v) = syn u - syn v := /-impl-/ by
  simp [sub_eq_add_neg, syn_add hu (show Summable (-v) from hv.neg), syn_neg]

theorem syn_smul {R : Type*} [NormedField R] [NormedAlgebra R ℂ] (c : R) (u : D d) :
    syn (c • u) = c • syn u := /-impl-/ by
  funext x
  simp only [Pi.smul_apply, syn, mul_smul_comm]
  simp only [Algebra.smul_def, tsum_mul_left]

theorem syn_sum {ι : Type*} (t : Finset ι) {u : ι → D d} (h : ∀ i ∈ t, Summable (u i)) :
    syn (∑ i ∈ t, u i) = ∑ i ∈ t, syn (u i) := /-impl-/ by
  funext x; simp only [syn, Finset.sum_apply, Finset.mul_sum]
  exact Summable.tsum_finsetSum (fun i hi => summable_syn (h i hi) x)

theorem syn_single (k : Z d) (z : ℂ) :
    syn (Pi.single k z) = fun x => wave (lat k) x * z := /-impl-/ by
  funext x; simp [syn, Pi.single_apply]

theorem syn_conjD (u : D d) : syn (conjD u) = fun x => conj (syn u x) := /-impl-/ by
  funext x; unfold syn conjD
  rw [← (Equiv.neg _).tsum_eq, Complex.conj_tsum]
  simp [lat_neg, conj_wave]

theorem syn_transD (a : X d) (u : D d) :
    syn (transD a u) = fun x => syn u (x+a) := /-impl-/ by
  simp [funext_iff, syn, transD, wave_add, mul_assoc]

theorem ofReal_synr (h : conjD u = u) (x : X d) : (synr u x : ℂ) = syn u x := /-impl-/ by
  have he : conj (syn u x) = syn u x := by rw [← congrFun (syn_conjD u) x, h]
  exact Complex.conj_eq_iff_re.mp he

theorem compat_fc (f : X d → ℂ) (hu : Summable u) : Compat (fc f) u := /-impl-/ by
  refine Compat.symm (fun k => ?_)
  refine (hu.norm.mul_right (∫ x, ‖f x‖ ∂μ d)).of_norm_bounded (fun l => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fc_le ..) (norm_nonneg _)

-- begin internal

private theorem hasSum_integral_mul_syn {e : ℕ} (hu : Summable u)
    {cut : X e → X d} (hc : ∀ k : Z d, Continuous fun x => wave (lat k) (cut x))
    {f : X e → ℂ} (hf : Integrable f (μ e)) :
    HasSum (fun k => ∫ x, f x * (wave (lat k) (cut x) * u k) ∂μ e)
      (∫ x, f x * syn u (cut x) ∂μ e) := by
  simp only [syn, ← tsum_mul_left, ← mul_assoc]
  apply hasSum_integral_of_summable_integral_norm
  · intro k
    exact (hf.mul_bdd (hc k).aestronglyMeasurable (.of_forall fun _ => (norm_wave ..).le)).mul_const _
  · simp only [norm_mul, norm_wave, mul_one, integral_mul_const]
    exact hu.norm.mul_left _

-- end internal

theorem pair_fc (hf : Integrable f (μ d)) (hu : Summable u) :
    pair (fc f) u = ∫ x, f x * syn u x ∂μ d := /-impl-/ by
  rw [pair_comm]
  simp only [pair, fc, lat_neg, neg_neg, ← integral_const_mul]
  apply HasSum.tsum_eq
  refine (hasSum_integral_mul_syn hu (cut := fun x => x)
    (fun _ => continuous_wave_right _) hf).congr_fun fun k => ?_
  exact integral_congr_ae (.of_forall fun x => by ac_rfl)

-- Pass from pairing at zero to multiplication at all frequencies.

theorem fc_mul_of_pair (h : ∀ ξ : X d,
    pair (fc fun x => wave ξ x * f x) u = ∫ x, wave ξ x * f x * g x ∂μ d) :
    fc (fun x => f x * g x) = mulD (fc f) u := /-impl-/ by
  funext k
  rw [mulD_comm, mulD, fc, ← lat_neg]
  simp only [← mul_assoc, ← h, fc_wave_mul]
  rw [pair_comm]
  simp [pair, sub_eq_add_neg, add_comm]

theorem fc_mul_syn (hf : Integrable f (μ d)) (hu : Summable u) :
    fc (fun x => f x * syn u x) = mulD (fc f) u := /-impl-/
  fc_mul_of_pair fun _ => pair_fc (integrable_wave_mul hf _) hu

/-- Synthesis has the given coefficients. -/
theorem fc_syn (hu : Summable u) : fc (syn u) = u := /-impl-/ by
  simpa [fc_const, mulD_comm _ u, mulD_single] using fc_mul_syn (integrable_const (1 : ℂ)) hu

/-! ### Uniqueness on continuous functions

Multiplying by a trig polynomial preserves having zero Fourier coefficients;
applying this repeatedly with the cosine peak centered at zero, we recover the
value there by concentration of mass. Finally translate.
-/

-- begin internal

private def peak (x : X d) : ℝ := (d+1) + ∑ i, Real.cos (x i)

private lemma peak_cont : Continuous (peak (d := d)) := by unfold peak; fun_prop

private lemma peak_pos (x : X d) : 0 < peak x := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => Real.neg_one_le_cos (x i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  unfold peak; linarith

private lemma peak_max (x : X d) (hx : x ∈ Metric.closedBall 0 π) (hx' : x ≠ 0) :
    peak x < peak (0 : X d) := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by simpa [funext_iff] using hx'
  have hi' : |x i| ≤ π := (norm_le_pi_norm x i).trans (mem_closedBall_zero_iff.mp hx)
  unfold peak
  rw [add_lt_add_iff_left]
  refine Finset.sum_lt_sum (fun j _ => by simpa using Real.cos_le_one (x j)) ⟨i, by simp, ?_⟩
  rw [← Real.cos_abs (x i)]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨abs_nonneg _, hi'⟩ (abs_pos.mpr hi)

private lemma fc_cos_zero (hi : Integrable f (μ d)) (h : fc f = 0) (i : Fin d) :
    fc (fun x => Real.cos (x i) * f x) = 0 := by
  let l : Z d := Pi.single i 1
  have hl : lat l = Pi.single i 1 := by funext j; simp [l, lat, Pi.single_apply]
  have hcos (x : X d) : (Real.cos (x i) : ℂ) =
      2⁻¹ * (wave (lat l) x + wave (lat (-l)) x) := by
    simp [lat_neg, hl, Complex.cos, wave, mul_comm Complex.I, div_eq_inv_mul]
  simp [hcos, mul_assoc, add_mul, fc_const_mul,
    fc_add (integrable_wave_mul hi _) (integrable_wave_mul hi _), fc_wave_mul, h, funext_iff]

private lemma peak_mul (hf : Continuous f) (h : fc f = 0) :
    fc (fun x => peak x * f x) = 0 := by
  have c (i : Fin d) : Continuous (fun x : X d => Real.cos (x i) * f x) := by fun_prop
  unfold peak
  generalize (d : ℝ) + 1 = a
  simp only [Complex.ofReal_add, Complex.ofReal_sum, add_mul, Finset.sum_mul]
  rw [fc_add ((integrable_μ hf).const_mul _) (integrable_μ (continuous_finsetSum _ fun i _ => c i)),
    fc_const_mul, fc_sum _ (fun i _ => integrable_μ (c i))]
  simp [-Complex.ofReal_cos, h, fc_cos_zero (integrable_μ hf) h]

private lemma eval_zero (hf : Continuous f) (h : fc f = 0) : f 0 = 0 := by
  let B := Metric.closedBall (0 : X d) π
  have h0 : (0 : X d) ∈ closure (interior B) :=
    subset_closure (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ Real.pi_pos))
  apply tendsto_nhds_unique
    (tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := volume) (isCompact_closedBall _ π) peak_cont.continuousOn peak_max
      (fun x _ => (peak_pos x).le) (peak_pos 0) h0 hf.continuousOn)
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [Measure.restrict_congr_set (cube_ae_closedBall d).symm, restrict_eq_smul_μ,
    integral_smul_measure, integral_smul_measure, ← fc_apply_zero]
  suffices fc (fun x => peak x ^ n • f x) = 0 by rw [this]; simp
  induction n with
  | zero => simpa
  | succ n ih =>
    simp only [pow_succ', mul_smul]
    exact peak_mul ((peak_cont.pow n).smul hf) ih

-- end internal

theorem eq_of_fc_eq (pf : Per f) (hf : Continuous f) (pg : Per g) (hg : Continuous g)
    (h : fc f = fc g) : f = g := /-impl-/ by
  funext a
  have hfc : Continuous fun x => f (x+a) := by fun_prop
  have hgc : Continuous fun x => g (x+a) := by fun_prop
  have he : fc (fun x => f (x+a) - g (x+a)) = 0 := by
    rw [fc_sub (integrable_μ hfc) (integrable_μ hgc), fc_translate pf, fc_translate pg, h, sub_self]
  simpa [sub_eq_zero] using eval_zero (hfc.sub hgc) he

theorem syn_fc (pf : Per f) (hf : Continuous f) (hs : Summable (fc f)) :
    syn (fc f) = f := /-impl-/
  eq_of_fc_eq (per_syn _) (continuous_syn hs) pf hf (fc_syn hs)

theorem sumBd_mulD {a b : ℝ} (hu : SumBd u a) (hv : SumBd v b) :
    SumBd (mulD u v) (a*b) := /-impl-/ by
  have h : SumBd (fun p : Z d × Z d => u p.1 * v p.2) (a*b) := by
    apply SumBd.prod
    intro s t
    simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (hu s) (hv t) (by positivity) hu.nonneg
  have hi : Function.LeftInverse (fun p => (p.2+p.1, p.1)) (fun p : Z d × Z d => (p.2, p.1-p.2)) :=
    fun p => by simp
  exact (h.comp hi.injective).tsum

theorem summable_mulD (hu : Summable u) (hv : Summable v) : Summable (mulD u v) := /-impl-/
  (sumBd_mulD (.of_abs hu.norm) (.of_abs hv.norm)).summable

theorem syn_mulD (hu : Summable u) (hv : Summable v) :
    syn (mulD u v) = syn u * syn v := /-impl-/ by
  have c := continuous_syn hu
  refine eq_of_fc_eq (per_syn _) (continuous_syn (summable_mulD hu hv)) ((per_syn u).mul (per_syn v))
    (c.mul (continuous_syn hv)) ?_
  rw [fc_syn (summable_mulD hu hv)]
  simpa only [fc_syn hu] using! (fc_mul_syn (integrable_μ c) hv).symm

/-! ### Spatial multipliers -/

/-- Extracting a coefficient on an affine slice: sum tokens whose pulled-back
frequency matches, weighted by their phase from the base point. -/
theorem hasSum_fc_affine {e : ℕ} (hu : Summable u)
    (cut : X e → X d) (freq : Z d → Z e) (c : D d)
    (hw : ∀ k y, wave (lat k) (cut y) = c k * wave (lat (freq k)) y)
    (j : Z e) :
    HasSum (fun k => if j = freq k then c k * u k else 0)
      (fc (fun y => syn u (cut y)) j) := /-impl-/ by
  have hc k : Continuous (fun y => wave (lat k) (cut y)) := by
    simp only [hw]; fun_prop
  refine (hasSum_integral_mul_syn hu hc
    (integrable_μ (continuous_wave_right (-lat j)))).congr_fun fun k => ?_
  simp only [hw, mul_assoc, mul_left_comm (c k)]
  change _ = fc (fun y => wave (lat (freq k)) y * (c k * u k)) j
  rw [fc_wave_mul, fc_const]
  simp [Pi.single_apply, sub_eq_zero]

/-- Projection onto all frequencies pulling back to a given one, as a
Fourier coefficient on a slice through the evaluation point. -/
theorem fc_syn_slice {e : ℕ} (cut : X e → X d) (freq : Z d → Z e)
    (hw : ∀ k y, wave (lat k) (cut y) = wave (lat (freq k)) y)
    {u : Z d → ℂ} (hu : Summable u) (b : X d) (j : Z e) :
    fc (fun y => syn u (b + cut y)) j =
      syn ({k | freq k = j}.indicator (fun _ => 1) * u) b := /-impl-/ by
  rw [← (hasSum_fc_affine hu _ freq (fun k => wave (lat k) b)
    (by intro; simp [wave_add, hw]) j).tsum_eq]
  simp [syn, Set.indicator, eq_comm]

-- begin internal

private lemma wave_cons (k : Z (d+1)) (t : ℝ) (y : X d) :
    wave (lat k) (X.cons t y) = wave (lat k) (X.cons t 0) * wave (lat (Fin.tail k)) y := by
  have e := X.dot_tail (lat k) (X.cons t y)
  simp only [wave, e, X.dot_tail (lat k) (X.cons t 0), X.cons_zero, X.tail_cons,
    dotProduct_zero, add_zero, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

-- end internal

/-- A finite multiplier in all but the first variable (`g` below) is a multiplier on
full frequency (multiplier function `M`). For absolutely converging input. -/
theorem fc_spatial {f : X (d+1) → ℂ} (h : Summable (fc f) ∧ syn (fc f) = f)
    (s : Finset (Z d)) (m : Z d → ℂ) :
    let M : D (d+1) := fun k => if Fin.tail k ∈ s then m (Fin.tail k) else 0
    let g := fun x : X (d+1) => ∑ j ∈ s,
      wave (lat j) (X.tail x) * m j * fc (fun y => f (X.cons (x 0) y)) j
    syn (M * fc f) = g ∧ fc g = M * fc f := /-impl-/ by
  intro M g
  have H (x) : HasSum (fun k => wave (lat k) x * (M * fc f) k) (g x) := by
    have hs := hasSum_sum (s := s) (fun j _ =>
      (hasSum_fc_affine h.1 _ _ _ (fun k => wave_cons k (x 0)) j).mul_left
        (wave (lat j) (X.tail x) * m j))
    rw [h.2] at hs
    refine hs.congr_fun fun k => ?_
    have wx := wave_cons k (x 0) (X.tail x)
    rw [X.cons_tail] at wx
    simp only [Pi.mul_apply, M, wx, mul_ite, mul_zero, Finset.sum_ite_eq']
    split
    · ac_rfl
    · simp
  have e : syn (M * fc f) = g := funext fun x => (H x).tsum_eq
  refine ⟨e, ?_⟩
  rw [← e]
  apply fc_syn
  simpa only [wave_zero, one_mul] using (H 0).summable

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus
