module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Laurent
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Taylor series via Laurent coefficients

`series f` uses `Laurent.coeff` at nonnegative orders; the map remains defined
and linear outside analytic germs.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open PowerSeries Filter Topology

def series : (ℂ → ℂ) →ₗ[ℂ] ℂ⟦X⟧ where
  toFun f := mk (fun n => Laurent.coeff n f)
  map_add' f g := by ext; simp
  map_smul' a f := by ext; simp

lemma coeff_series (n : ℕ) (f : ℂ → ℂ) :
    coeff n (series f) = Laurent.coeff n f :=
  coeff_mk n (fun n => Laurent.coeff n f)

variable {f g : ℂ → ℂ}

lemma series_congr_ne (h : f =ᶠ[𝓝[≠] 0] g) : series f = series g :=
  PowerSeries.ext fun _ => by rw [coeff_series, coeff_series, Laurent.coeff_congr _ h]

lemma series_congr (h : f =ᶠ[𝓝 0] g) : series f = series g :=
  series_congr_ne (h.filter_mono nhdsWithin_le_nhds)

lemma series_const (a : ℂ) : series (fun _ => a) = C a := by
  ext n; simp [coeff_series, Laurent.coeff_const, coeff_C]

lemma series_one : series 1 = 1 := (series_const 1).trans (map_one _)

lemma series_id : series (fun z => z) = X := by
  ext n
  rw [coeff_series, coeff_X]
  simpa [show (1:ℤ)=n ↔ n=1 by omega] using Laurent.coeff_term n 1 1

lemma series_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    series (f*g) = series f * series g := by
  ext n
  have he : Function.Injective (fun i : Fin (n+1) => (i.val : ℤ)) := by
    intro a b h; exact Fin.ext (Int.ofNat_inj.mp h)
  have h := Laurent.Starts.convolve he (Laurent.starts_holo hf)
    (Laurent.starts_holo hg) (n:ℤ) (fun i h0 h1 => ⟨⟨i.toNat, by omega⟩, Int.toNat_of_nonneg h0⟩)
  rw [coeff_series, h, mul_comm (series f), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_series, coeff_series, Int.ofNat_sub (by omega : i.val ≤ n), mul_comm]

lemma series_fun_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    series (fun z => f z * g z) = series f * series g := series_mul hf hg

lemma series_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    series (f^n) = series f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, series_one]
  | succ n ih => rw [pow_succ, pow_succ, series_mul (hf.pow n) hf, ih]

lemma series_fun_pow (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    series (fun z => f z ^ n) = series f ^ n := series_pow hf n

lemma series_fun_add (f g : ℂ → ℂ) :
    series (fun z => f z + g z) = series f + series g := series.map_add _ _

lemma series_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) :
    series (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, series (f i) := by
  simpa only [← Finset.sum_apply] using map_sum series f s

lemma series_poly (p : Polynomial ℂ) :
    series (fun z => p.eval z) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, series_fun_add, hp, hq, Polynomial.coe_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [series_fun_mul (g := fun z => z^n) analyticAt_const (analyticAt_id.pow n), series_const,
      series_fun_pow (f := fun z => z) analyticAt_id, series_id]
    simp

lemma series_deriv (hf : AnalyticAt ℂ f 0) :
    series (deriv f) = derivative (series f) := by
  ext n
  rw [coeff_series, Laurent.coeff_deriv_holo hf, coeff_derivative, coeff_series]
  push_cast; ring

lemma constantCoeff_series (hf : AnalyticAt ℂ f 0) : constantCoeff (series f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_series]; exact Laurent.coeff_zero hf

lemma coeff_one_series (hf : AnalyticAt ℂ f 0) :
    coeff 1 (series f) = deriv f 0 := by
  rw [coeff_series]; exact Laurent.coeff_one hf

lemma series_inj (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    series f = series g ↔ f =ᶠ[𝓝 0] g := by
  refine ⟨fun h => ?_, series_congr⟩
  have hs : series (f-g) = 0 := by rw [map_sub, h, sub_self]
  have ha : AnalyticAt ℂ (f-g) 0 := hf.sub hg
  have hc (n : ℤ) : Laurent.coeff n (f-g) = 0 := by
    by_cases hn : n < 0
    · exact Laurent.coeff_negative ha hn
    rw [← Int.toNat_of_nonneg (not_lt.mp hn), ← coeff_series, hs, map_zero]
  have hm : f - g =ᶠ[𝓝[≠] 0] 0 := by
    by_contra hn
    obtain ⟨n, _, _, h0, _, h⟩ := Laurent.leading ha.meromorphicAt hn
    exact h0 (h.symm.trans (hc _))
  filter_upwards [eventually_nhdsWithin_iff.mp hm] with z hz
  by_cases e : z = 0
  · rw [e, ← constantCoeff_series hf, ← constantCoeff_series hg, h]
  exact sub_eq_zero.mp (hz e)

lemma analytic_dslope (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨_, h⟩ := hf
  exact ⟨_, h.has_fpower_series_dslope_fslope⟩

lemma series_comp_step (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    series (f ∘ g) = C (f 0) + series g * series (dslope f 0 ∘ g) := by
  have hd : AnalyticAt ℂ (dslope f 0) (g 0) := h0.symm ▸ analytic_dslope hf
  rw [← series_mul hg (hd.comp hg), ← series_const, ← map_add]
  congr 1; ext z
  change f (g z) = f 0 + g z * dslope f 0 (g z)
  rw [add_comm, ← sub_eq_iff_eq_add]
  simpa using (sub_smul_dslope f 0 (g z)).symm

lemma series_step (hf : AnalyticAt ℂ f 0) :
    series f = C (f 0) + X * series (dslope f 0) := by
  simpa [series_id, Function.comp_def] using
    series_comp_step (g := fun z => z) hf analyticAt_id rfl

lemma series_comp (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) :
    series (f ∘ g) = (series f).subst (series g) := by
  have hzero : constantCoeff (series g) = 0 := (constantCoeff_series hg).trans h0
  have hs := HasSubst.of_constantCoeff_zero hzero
  suffices ∀ n : ℕ, X^n ∣ series (f ∘ g) - (series f).subst (series g) by
    rw [← sub_eq_zero]
    ext n; rw [map_zero]
    exact X_pow_dvd_iff.mp (this (n+1)) _ (by omega)
  intro n
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [series_comp_step hf hg h0, series_step hf, subst_add hs, subst_mul hs,
        subst_C, subst_X hs]
    erw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr hzero) (ih (analytic_dslope hf))

def multi (P : ℂ⟦X⟧) : FormalMultilinearSeries ℂ ℂ ℂ :=
  .ofScalars ℂ (fun n => coeff n P)

lemma multi_injective : Function.Injective multi :=
  fun _ _ h => ext (congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ h))

lemma multi_apply (P : ℂ⟦X⟧) (n : ℕ) (z : ℂ) :
    multi P n (fun _ => z) = coeff n P * z ^ n := by
  rw [multi, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

lemma multi_norm (P : ℂ⟦X⟧) (n : ℕ) : ‖multi P n‖ = ‖coeff n P‖ :=
  FormalMultilinearSeries.ofScalars_norm ..

lemma multi_radius {P : ℂ⟦X⟧} {r : NNReal} {M : ℝ}
    (h : ∀ n, ‖coeff n P‖ * (r:ℝ)^n ≤ M) :
    ↑r ≤ (multi P).radius :=
  (multi P).le_radius_of_bound M (by simpa only [multi_norm])

lemma multi_radius_pos {P : ℂ⟦X⟧} {r M : ℝ} (hr : 0 < r)
    (h : ∀ n, ‖coeff n P‖ * r^n ≤ M) : 0 < (multi P).radius :=
  lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < (⟨r,hr.le⟩ : NNReal) from hr)) (multi_radius h)

lemma multi_series (hf : AnalyticAt ℂ f 0) :
    HasFPowerSeriesAt f (multi (series f)) 0 := by
  unfold multi
  simp only [coeff_series, Laurent.coeff_nat _ hf]
  exact hf.hasFPowerSeriesAt

lemma multi_iff {P : ℂ⟦X⟧} :
    HasFPowerSeriesAt f (multi P) 0 ↔ AnalyticAt ℂ f 0 ∧ series f = P := by
  refine ⟨fun h => ⟨h.analyticAt,multi_injective ?_⟩, ?_⟩
  · exact (multi_series h.analyticAt).eq_formalMultilinearSeries h
  · rintro ⟨hf, rfl⟩
    exact multi_series hf

lemma eventually_hasSum (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n (series f) * z^n) (f z) := by
  simpa only [multi_apply, zero_add] using (multi_series hf).eventually_hasSum

lemma exists_series {P : ℂ⟦X⟧} {r M : ℝ} (hr : 0 < r)
    (h : ∀ n, ‖coeff n P‖ * r^n ≤ M) :
    ∃ f, AnalyticAt ℂ f 0 ∧ series f = P :=
  ⟨_, multi_iff.mp ((multi P).hasFPowerSeriesOnBall (multi_radius_pos hr h)).hasFPowerSeriesAt⟩

lemma bounds_of_hasSum {P : ℂ⟦X⟧}
    (h : ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n P * z^n) (f z)) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ n, ‖coeff n P‖ * r^n ≤ M := by
  obtain ⟨z,hz,h⟩ := (eventually_mem_nhdsWithin (a := (0:ℂ)) (s := {0}ᶜ)).and
    (h.filter_mono nhdsWithin_le_nhds) |>.exists
  obtain ⟨M,hM⟩ := h.summable.tendsto_atTop_zero.norm.bddAbove_range
  exact ⟨‖z‖,norm_pos_iff.mpr hz, M, fun n => by
    simpa using hM (Set.mem_range_self n)⟩

lemma bounds_series (hf : AnalyticAt ℂ f 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, ∀ n, ‖coeff n (series f)‖ * r^n ≤ M :=
  bounds_of_hasSum (eventually_hasSum hf)

lemma series_of_hasSum {P : ℂ⟦X⟧}
    (h : ∀ᶠ z in 𝓝 0, HasSum (fun n => coeff n P * z^n) (f z)) :
    AnalyticAt ℂ f 0 ∧ series f = P := by
  obtain ⟨r, hr, M, hm⟩ := bounds_of_hasSum h
  obtain ⟨g,hg,rfl⟩ := exists_series hr hm
  have hfg : f =ᶠ[𝓝 0] g :=
    (h.and (eventually_hasSum hg)).mono fun _ hs => hs.1.unique hs.2
  exact ⟨hg.congr hfg.symm, series_congr hfg⟩

section subst

variable {R : Type*} [CommRing R]

lemma coeff_pow_zero {P : R⟦X⟧} (hp : constantCoeff P = 0) {m n : ℕ} (h : m < n) :
    coeff m (P^n) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hp) n) m h

lemma coeff_subst_range {P : R⟦X⟧} (hp : constantCoeff P = 0) (Q : R⟦X⟧) (n : ℕ) :
    coeff n (Q.subst P) =
      ∑ j ∈ Finset.range (n+1), coeff j Q * coeff n (P^j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hp)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ fun j hj => Finset.mem_range.mpr ?_
  by_contra! h
  exact hj (by dsimp; rw [coeff_pow_zero hp (by omega), mul_zero])

end subst

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
