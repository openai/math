module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Discrim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteCore
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree

/-!
# Basic properties of displacement measures

Inversion, integrability, pushforward. `gammaTotal` has locally finitely many
summands and is a sigma finite measure.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory Set Displacement Guard
open scoped ENNReal

variable {F : Level}

open Filter Level

section PlaceWise

variable (F) (w : Place F)

@[simp] lemma gamma_one : gamma F w {1} = 0 := by
  cases w with
  | finite w => exact gamma_finite_one w
  | infinite w => simp

lemma ae_gamma_ne_one : ∀ᵐ x ∂gamma F w, x ≠ 1 := by
  rw [ae_iff]
  rw [show {x : F.Time | ¬x ≠ 1} = {1} by ext; simp, gamma_one]

lemma gamma_lt_top {s} (hs : IsCompact s) (h1 : 1 ∉ s) : gamma F w s < ∞ := by
  cases w with
  | finite w => exact gamma_finite_lt_top w hs
  | infinite w => exact gamma_infinite_lt_top w hs h1

lemma lintegral_gamma_inv {f : F.Time → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ENNReal.ofReal x⁻¹.R * f x⁻¹ ∂gamma F w) =
      ∫⁻ x, f x ∂gamma F w := by
  cases w with
  | finite w => exact lintegral_gamma_finite_inv w _
  | infinite w => exact lintegral_gamma_infinite_inv w hf

lemma lintegral_gamma_restr {E : Level} (h : E ≤ F)
    {f : E.Time → ℝ≥0∞} (hf : Measurable f) (h1 : f 1 = 0) :
    (∫⁻ x, f (restrTime h x) ∂gamma F w) = ∫⁻ x, f x ∂gamma E (below h w) := by
  cases w with
  | finite w => exact lintegral_gamma_finite_restr w h h1
  | infinite w => exact lintegral_gamma_infinite_restr w h hf

lemma gamma_preimage_restr {E : Level} (h : E ≤ F) {s : Set E.Time}
    (hs : MeasurableSet s) (h1 : 1 ∉ s) :
    gamma F w (restrTime h ⁻¹' s) = gamma E (below h w) s := by
  have hh := lintegral_gamma_restr F w h ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
    (indicator_of_notMem h1 _)
  simp_rw [← indicator_comp_right] at hh
  have ht : MeasurableSet (restrTime h ⁻¹' s) := hs.preimage (by fun_prop)
  simpa [Function.comp_def, lintegral_indicator hs, lintegral_indicator ht] using hh

lemma ae_gamma_smul : ∀ᵐ x ∂gamma F w, x.g • w = w := by
  cases w with
  | finite w =>
    filter_upwards [ae_gamma_mem_deck w] with x hx
    rcases hx with ⟨j, -, hg⟩
    rw [Place.smul_finite, FPlace.mem_decompOver.mp (w.frobCoset_subset ℚ hg)]
  | infinite w =>
    filter_upwards [ae_gamma_infinite w] with x hx
    rw [Place.smul_infinite, IPlace.smul_eq_iff.mpr hx]

lemma integrable_gamma {f : F.Time → ℝ}
    (hm : Measurable f) (hk : HasCompactSupport f)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t, 1⟩| ≤ D * |t|) :
    Integrable f (gamma F w) := by
  cases w with
  | infinite w => exact integrable_gamma_infinite w hm hk hC hD
  | finite w =>
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    exact (integrableOn_const (gamma_finite_lt_top w hk).ne).mono' hm.aestronglyMeasurable
      (ae_of_all _ (by simpa [Real.norm_eq_abs] using hC))

private lemma sigmaFinite_aux (μ : Measure F.Time) (h1 : μ {1} = 0)
    (h : ∀ s, IsCompact s → 1 ∉ s → μ s < ∞) : SigmaFinite μ := by
  let U := ({1} : Set F.Time)ᶜ
  have : LocallyCompactSpace U := isClosed_singleton.isOpen_compl.locallyCompactSpace
  obtain ⟨K, hK, hc⟩ := SigmaCompactSpace.exists_compact_covering (X := U)
  let s (n : ℕ) := Subtype.val '' (K n)
  refine Measure.sigmaFinite_of_countable ((countable_range s).insert {1}) ?_ ?_
  · rintro _ (rfl|⟨n,rfl⟩)
    · rw [h1]; simp
    refine h _ ((hK n).image continuous_subtype_val) ?_
    rintro ⟨x, -, hx⟩
    exact x.prop (mem_singleton_iff.mpr hx)
  rw [sUnion_insert, sUnion_range, ← image_iUnion, hc, image_univ, Subtype.range_val]
  exact union_compl_self _

instance : SigmaFinite (gamma F w) :=
  sigmaFinite_aux F _ (gamma_one F w) (fun _ => gamma_lt_top F w)

end PlaceWise

lemma eventually_inertiaOver_eq_bot (F : Level) :
    ∀ᶠ w : FPlace F in cofinite, w.inertiaOver ℚ = ⊥ := by
  filter_upwards [FPlace.tendsto_p.eventually (eventually_unram F)] with w hw
  rw [← Subgroup.card_eq_one, w.card_inertiaOver ℚ]
  exact (unram_iff_ramificationIdx w).mp hw

lemma tendsto_log_p (F : Level) :
    Tendsto (fun w : FPlace F => Real.log w.p) cofinite atTop := by
  refine Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ?_)
  rw [← Nat.cofinite_eq_atTop]
  exact Subtype.val_injective.tendsto_cofinite.comp FPlace.tendsto_p

lemma ae_gamma_unram (w : FPlace F) (hw : w.inertiaOver ℚ = ⊥) :
    ∀ᵐ x ∂gamma F (.finite w),
      ∃ j : ℤ, j ≠ 0 ∧ x = atom w j (w.frobOver ℚ ^ j) := by
  filter_upwards [ae_gamma_mem_deck w, ae_gamma_ne_one F (.finite w)] with x hx hn
  rcases hx with ⟨j, ht, hg⟩
  rw [FPlace.mem_frobCoset, hw, Subgroup.mem_bot, inv_mul_eq_one] at hg
  have e : x = atom w j (w.frobOver ℚ ^ j) := TimeType.ext ht hg.symm
  refine ⟨j, ?_, e⟩
  rintro rfl
  exact hn (by simpa using e)

lemma gamma_unram_log (w : FPlace F) (hw : w.inertiaOver ℚ = ⊥) :
    (gamma F (.finite w)).restrict {x | x.t = Real.log w.p} =
      ENNReal.ofReal (Real.log w.p) • Measure.dirac (⟨Real.log w.p, w.frobOver ℚ⟩ : F.Time) := by
  set μ := (gamma F (.finite w)).restrict {x | x.t = Real.log w.p}
  let y : F.Time := ⟨Real.log w.p, w.frobOver ℚ⟩
  have h0 : ∀ᵐ x ∂μ, x.t = Real.log w.p := ae_restrict_mem (measurableSet_eq_fun (by fun_prop) measurable_const)
  have h : ∀ᵐ x ∂μ, x = y := by
    filter_upwards [h0, ae_restrict_of_ae (ae_gamma_unram w hw)] with x hx he
    rcases he with ⟨j, _, rfl⟩
    have hj : (j : ℝ) = 1 := (mul_left_inj' (log_pos w).ne').mp (by simpa using hx)
    have : j = 1 := by exact_mod_cast hj
    subst j
    simp [atom, y]
  have he : μ univ = ENNReal.ofReal (Real.log w.p) := by
    simpa [μ] using gamma_finite_time_singleton_pos w (show (0:ℤ) < 1 by decide)
  calc
    _ = Measure.map (fun x => x) μ := Measure.map_id.symm
    _ = Measure.map (fun _ => y) μ := Measure.map_congr h
    _ = _ := by rw [Measure.map_const, he]

lemma eventually_gamma_eq_zero {s : Set F.Time} (hs : IsCompact s) :
    ∀ᶠ w in cofinite, gamma F w s = 0 := by
  obtain ⟨C, hC⟩ := (hs.image (show Continuous fun x => |x.t| by fun_prop)).bddAbove
  have h : ∀ᶠ w : FPlace F in cofinite, gamma F (.finite w) s = 0 := by
    filter_upwards [eventually_inertiaOver_eq_bot F,
      (tendsto_log_p F).eventually (eventually_gt_atTop C)] with w hw hlog
    suffices ∀ᵐ x ∂gamma F (.finite w), x ∉ s by
      simpa [ae_iff] using this
    filter_upwards [ae_gamma_unram w hw] with x hx
    rcases hx with ⟨j, hj, rfl⟩
    intro hs
    have he := @hC _ (mem_image_of_mem _ hs)
    rw [atom_t, abs_mul, abs_of_pos (log_pos w)] at he
    apply hlog.not_ge
    refine le_trans (le_mul_of_one_le_left (log_pos w).le ?_) he
    exact_mod_cast Int.one_le_abs hj
  apply eventually_cofinite.mpr
  refine (((eventually_cofinite.mp h).image Place.finite).union
    (finite_range Place.infinite)).subset ?_
  rintro (w|w) h
  · exact Or.inl ⟨w,h,rfl⟩
  · exact Or.inr ⟨w,rfl⟩

section Total

variable (F)

lemma gammaTotal_apply (s) :
    gammaTotal F s = ∑' w, ENNReal.ofReal (F.mass w) * gamma F w s := by
  rw [gammaTotal, Measure.sum_apply_of_countable]
  simp

@[simp] lemma gammaTotal_one : gammaTotal F {1} = 0 := by simp [gammaTotal_apply]

lemma gammaTotal_lt_top {s} (hs : IsCompact s) (h1 : 1 ∉ s) :
    gammaTotal F s < ∞ := by
  rw [gammaTotal_apply]
  let t := (eventually_cofinite.mp (eventually_gamma_eq_zero hs)).toFinset
  rw [tsum_eq_sum (s := t)]
  · exact ENNReal.sum_lt_top.mpr fun w _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (gamma_lt_top F w hs h1)
  · intro w hw
    have : gamma F w s = 0 := by simpa [t] using hw
    rw [this, mul_zero]

instance : SigmaFinite (gammaTotal F) :=
  sigmaFinite_aux F _ (gammaTotal_one F) (fun _ => gammaTotal_lt_top F)

lemma lintegral_gammaTotal (f : F.Time → ℝ≥0∞) :
    (∫⁻ x, f x ∂gammaTotal F) =
      ∑' w, ENNReal.ofReal (F.mass w) * ∫⁻ x, f x ∂gamma F w := by
  rw [gammaTotal, lintegral_sum_measure]
  simp [lintegral_smul_measure]

lemma eventually_ae_gamma_eq_zero {f : F.Time → ℝ} (hk : HasCompactSupport f) :
    ∀ᶠ w in cofinite, f =ᵐ[gamma F w] 0 := by
  filter_upwards [eventually_gamma_eq_zero hk] with w hw
  rw [EventuallyEq, ae_iff]
  exact measure_mono_null (subset_tsupport _) hw

lemma integrable_gammaTotal_of_all {f : F.Time → ℝ} (hk : HasCompactSupport f)
    (h : ∀ w, Integrable f (gamma F w)) :
    Integrable f (gammaTotal F) := by
  unfold gammaTotal
  refine integrable_sum_measure (fun w => (h w).smul_measure ENNReal.ofReal_ne_top) ?_
  apply summable_of_hasFiniteSupport
  refine eventually_cofinite.mp ?_
  filter_upwards [eventually_ae_gamma_eq_zero F hk] with w hw
  rw [integral_smul_measure, integral_congr_ae (show (fun x => ‖f x‖) =ᵐ[gamma F w] 0 by
    filter_upwards [hw] with x hx; simp [hx])]
  simp

lemma integrable_gammaTotal {f : F.Time → ℝ}
    (hm : Measurable f) (hk : HasCompactSupport f)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ t, |f ⟨t, 1⟩| ≤ D * |t|) :
    Integrable f (gammaTotal F) :=
  integrable_gammaTotal_of_all F hk (fun _ => integrable_gamma F _ hm hk hC hD)

lemma hasSum_integral_gammaTotal {f : F.Time → ℝ} (hi : Integrable f (gammaTotal F)) :
    HasSum (fun w => F.mass w * ∫ x, f x ∂gamma F w) (∫ x, f x ∂gammaTotal F) := by
  rw [gammaTotal] at *
  simpa only [integral_smul_measure, ENNReal.toReal_ofReal (F.mass_pos _).le, smul_eq_mul]
    using hasSum_integral_measure hi

lemma hasSum_gammaTotal_real {s} (hs : gammaTotal F s ≠ ∞) :
    HasSum (fun w => F.mass w * (gamma F w).real s) ((gammaTotal F).real s) := by
  rw [gammaTotal_apply] at hs
  rw [Measure.real, gammaTotal_apply, ENNReal.tsum_toReal_eq]
  · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (F.mass_pos _).le, Measure.real]
      using ENNReal.hasSum_toReal hs
  · exact ENNReal.ne_top_of_tsum_ne_top hs

end Total

lemma Level.tsum_mass_below {L : Level} (h : F ≤ L) (v : Place F) :
    (∑' w : {w : Place L // below h w = v}, L.mass w.val) = F.mass v := by
  let : Algebra F L := (incl h).toAlgebra
  change (∑' w : {w : Place L // w.below F = v}, L.mass w.val) = _
  rw [tsum_fintype]
  unfold Level.mass Level.degree
  rw [← Finset.sum_div, ← Nat.cast_sum, v.sum_localDegree L,
    ← Module.finrank_mul_finrank ℚ F L, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by exact_mod_cast (Module.finrank_pos (R := (F:Type)) (M := (L:Type))).ne')]

lemma Level.tsum_ofReal_mass_below {L : Level} (h : F ≤ L) (v : Place F) :
    (∑' w : {w : Place L // below h w = v}, ENNReal.ofReal (L.mass w.val)) =
      ENNReal.ofReal (F.mass v) := by
  have : Finite {w : Place L // below h w = v} := by
    let : Algebra F L := (incl h).toAlgebra
    change Finite {w : Place L // w.below F = v}
    infer_instance
  let := Fintype.ofFinite {w : Place L // below h w = v}
  rw [← Level.tsum_mass_below h v, tsum_fintype, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => (L.mass_pos _).le)]

lemma gammaTotal_preimage_restr {E : Level} (h : E ≤ F) {s : Set E.Time}
    (hs : MeasurableSet s) (h1 : 1 ∉ s) :
    gammaTotal F (restrTime h ⁻¹' s) = gammaTotal E s := by
  rw [gammaTotal_apply, gammaTotal_apply,
    ← ENNReal.tsum_fiberwise _ (below h)]
  apply tsum_congr
  intro v
  rw [← Level.tsum_ofReal_mass_below h v, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro w
  rw [gamma_preimage_restr F _ h hs h1,
    show below h w = v from w.2]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
