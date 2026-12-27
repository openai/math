module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Appendix.Restore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.SpecScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.API
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Harmonic

/-!
# Support from disk tests. Assembly from finite combinations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD BSD.P3 BSD.P4.Spec
open MeasureTheory Filter Metric Set Real Asymptotics
open Bornology Potential.Normalized
open scoped Topology ENNReal

namespace BSDSpec.Ports.Appendix.Restore
open Disk

variable {W : ℂ → ℝ} {μ : Mass} {K : Set ℂ} {z : ℂ} {θ q : ℝ}

abbrev num (μ : Mass) : Potential.Mass := ⟨μ.pos, μ.neg⟩

theorem finite (μ : Mass) {S : Set ℂ} : (num μ).FiniteOn S :=
  ⟨fun _ h _ => (μ.finite _ h).1, fun _ h _ => (μ.finite _ h).2⟩

def lift (m : Potential.Mass) (h : m.FiniteOn univ) : Mass :=
  ⟨m.pos, m.neg, fun _ hk => ⟨h.pos hk (subset_univ _), h.neg hk (subset_univ _)⟩⟩

theorem curvature : Curvature W μ ↔ Potential.HasCurvature W (num μ) :=
  ⟨fun h => ⟨isOpen_univ, locallyIntegrableOn_univ.mpr h.locallyIntegrable,
     finite μ, fun φ hφ hc _ => h.test φ hφ hc⟩,
   fun h => ⟨h.univ_locallyIntegrable, fun φ hφ hc => h.test φ hφ hc (subset_univ _)⟩⟩

scoped instance (μ : Mass) : IsFiniteMeasureOnCompacts μ.pos :=
  ⟨fun _ h => (μ.finite _ h).1⟩

scoped instance (μ : Mass) : IsFiniteMeasureOnCompacts μ.neg :=
  ⟨fun _ h => (μ.finite _ h).2⟩

theorem Tests.supported (ht : Tests μ K) (hK : IsClosed K) : Supported μ K := by
  have h := Potential.HasCurvature.zero hK.isOpen_compl
  have h' := h.congr_eval (finite μ) fun z r hr hs =>
    (Potential.Mass.eval_zero _).trans (ht z r hr hs).symm
  ext S hm
  rw [Measure.restrict_apply hm, Measure.restrict_apply hm]
  have hi := hm.inter hK.measurableSet.compl
  rw [hi.measure_eq_iSup_isCompact, hi.measure_eq_iSup_isCompact μ.neg]
  refine iSup_congr fun M => iSup_congr fun hs => iSup_congr fun hc => ?_
  have hh := h'.eval_eq h hc (hs.trans inter_subset_right)
  rw [Potential.Mass.eval_zero] at hh
  exact (ENNReal.toReal_eq_toReal_iff' hc.measure_lt_top.ne hc.measure_lt_top.ne).mp
    (sub_eq_zero.mp hh)

theorem Supported.tests (h : Supported μ K) : Tests μ K := by
  intro z r hr hs
  have hh := congrArg (fun ν : Measure ℂ => ν (closedBall z r)) h
  simp only [Measure.restrict_apply measurableSet_closedBall, inter_eq_self_of_subset_left hs] at hh
  rw [Mass.val, measureReal_def, hh, ← measureReal_def, sub_self]

def V (μ : Mass) (K : Set ℂ) (z : ℂ) : ℝ :=
  (∫ a in K, logKernel z a ∂μ.pos) - ∫ a in K, logKernel z a ∂μ.neg

private theorem via (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] (hK : IsCompact K) :
    Potential.HasCurvature (fun z => ∫ a in K, logKernel z a ∂ν)
      (.ofMeasure (ν.restrict K)) ∧
    (∀ᵐ z ∂volume, IntegrableOn (logKernel z) K ν ∧ ν {z} = 0) := by
  have : IsFiniteMeasure (ν.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨hc, ha⟩ := Potential.hasCurvature_integral_log (ν.restrict K) hK (by
    simp [Measure.restrict_apply' hK.measurableSet])
  refine ⟨hc, ha.and ?_⟩
  have h : {z | 0 < ν {z}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  filter_upwards [h.ae_notMem volume] with z hz
  exact le_antisymm (not_lt.mp hz) bot_le

theorem represents_V (hK : IsCompact K) (h : W =ᵐ[volume] V μ K) :
    Represents μ K W := by
  filter_upwards [(via μ.pos hK).2, (via μ.neg hK).2, h] with z hp hn he
  exact ⟨hp.2, hn.2, hp.1, hn.1, he⟩

theorem Supported.curvature_V (h : Supported μ K) (hK : IsCompact K) :
    Curvature (V μ K) μ := by
  refine curvature.mpr (((via μ.pos hK).1.sub (via μ.neg hK).1).congr_eval (finite μ) ?_)
  intro z r _ _
  have hc := isCompact_closedBall z r
  simp only [Potential.Mass.eval, Potential.Mass.pos_sub, Potential.Mass.pos_ofMeasure,
    Potential.Mass.neg_ofMeasure, add_zero, Potential.Mass.neg_sub, zero_add]
  have split (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] :
      ν.real (closedBall z r) =
        (ν.restrict K).real (closedBall z r) + (ν.restrict Kᶜ).real (closedBall z r) := by
    rw [← measureReal_add_apply hc.measure_lt_top.ne hc.measure_lt_top.ne,
      Measure.restrict_add_restrict_compl hK.measurableSet]
  unfold Supported at h
  rw [split μ.pos, split μ.neg, h]
  ring

variable {ι : Type} [Fintype ι] (c : ι → ℝ) (f : ι → ℂ → ℝ) (m : ι → Mass)

theorem combines (h : ∀ i, Curvature (f i) (m i)) : Combines c f m := by
  have hc i := (curvature.mp (h i)).smul (c i)
  have hc' (s : Finset ι) := Potential.HasCurvature.sum (I := s) isOpen_univ fun i _ => hc i
  constructor
  · refine ⟨lift _ (hc' Finset.univ).finite, curvature.mpr (hc' _), ?_⟩
    intro K hK
    refine (Potential.Mass.eval_sum (I := Finset.univ)
      (fun i _ => (hc i).finite.total hK (subset_univ _))).trans ?_
    simp_rw [Potential.Mass.eval_smul]
    rfl
  · simp only [normalized_iff]
    exact fun hs => Potential.Normalized.sum fun i _ => (hs i).smul (c i)
  · intro θ q hd
    unfold combination
    classical
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Decay, Pi.zero_apply, abs_zero, integral_zero]
      exact isLittleO_zero _ _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine thin_add (hc i).univ_locallyIntegrable (hc' s).univ_locallyIntegrable ?_ ih
      simp only [Thin, A, Pi.smul_apply, smul_eq_mul, abs_mul, integral_const_mul]
      exact IsLittleO.const_mul_left (hd i) _
  · simp only [near_iff]
    intro z a ha
    rw [combination, Finset.sum_fn]
    exact tendsto_finsetSum _ fun i _ => (ha i).const_mul (c i)

theorem little_rpow {a b : ℝ} (h : a < b) :
    (fun R : ℝ => R ^ a) =o[atTop] fun R => R ^ b := by
  rw [isLittleO_iff_tendsto']
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr h)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [neg_sub, Real.rpow_sub hR]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact fun he => ((Real.rpow_pos_of_pos hR _).ne' he).elim

theorem Decay.weaken {q' : ℝ} (h : Decay W θ q) (hq : q' ≤ q) : Decay W θ q' := by
  rcases hq.eq_or_lt with rfl | hq
  · exact h
  · exact IsLittleO.trans h (little_rpow (by linarith))

theorem decay_zero : Decay W θ 0 ↔ Thin W θ (fun R => R ^ 2) := by
  rw [Decay, sub_zero]
  simp_rw [Real.rpow_two]
  rfl

variable {P : Laurent.Plaza} {L : Laurent.Alphabet P} {B : Board L ℂ} {C : Canvas B}

private theorem leAbs (F : Rows B) (z : ℂ) :
    ENNReal.ofReal |F.Φ z| ≤ F.absSum z := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_)
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  cases F.u i z <;> simp [EReal.abs_def]

theorem stable (F : Exact.Family C) (h : Exact.Stable F) (hi : LocallyIntegrable F.rows.Φ) :
    Normalized F.rows.Φ ∧ Decay F.rows.Φ (1/2) 1 := by
  have est (z : ℂ) (r c : ℝ) (hc : 0 ≤ c)
      (hle : (∫⁻ w in closedBall z r, F.rows.absSum w) ≤ ENNReal.ofReal c) :
      A F.rows.Φ z r ≤ c := by
    rw [← ENNReal.ofReal_le_ofReal_iff hc, A,
      ofReal_integral_eq_lintegral_ofReal (Ai hi) (Eventually.of_forall fun _ => abs_nonneg _)]
    exact (lintegral_mono (leAbs _)).trans hle
  have hd : Decay F.rows.Φ (1/2) 1 := by
    obtain ⟨c,hc⟩ := h.sharp
    simp only [Decay, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one]
    refine IsBigO.trans_isLittleO ?_ (isLittleO_const_id_atTop |c|)
    apply O_aux (fun _ => A_nonneg)
    filter_upwards [hc] with R hR
    rw [show 1/2 * R = R/2 by ring]
    exact est _ _ _ (abs_nonneg _) (hR.trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  refine ⟨⟨hi, ?_, ⟨1/2, by norm_num, decay_zero.mp (hd.weaken zero_le_one)⟩⟩, hd⟩
  obtain ⟨n,hg⟩ := h.growth
  refine ⟨n, ((O_aux (fun _ => A_nonneg) ?_).trans
    ((isBigO_refl ..).const_mul_left ((2:ℝ)^n)))⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
  have hr : 0 ≤ R := by linarith
  refine (est _ _ _ (by positivity) (hg R hr)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem Independent.finite (h : Independent K q) : K.Finite :=
  LinearIndependent.finite h

private theorem atoms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype K] (g : ℂ → E) :
    ((∫ a in K, g a ∂μ.pos) - ∫ a in K, g a ∂μ.neg) =
      ∑ a : K, μ.val {a.val} • g a := by
  have hk : K.Finite := Set.toFinite _
  have aux (ν : Measure ℂ) [IsLocallyFiniteMeasure ν] :=
    setIntegral_countable g hk.countable (μ := ν)
      ((hk.continuousOn g).integrableOn_compact hk.isCompact)
  rw [aux, aux, tsum_fintype, tsum_fintype]
  simp_rw [Mass.val, sub_smul, Finset.sum_sub_distrib]

theorem Independent.zero (h : Independent K q) (hm : ∀ j ≤ ⌊q⌋₊, moment μ K j = 0) :
    V μ K = 0 := by
  let : Fintype K := h.finite.fintype
  have ha : ∀ a : K, μ.val {a.val} = 0 := by
    apply Fintype.linearIndependent_iff.mp h
    funext j
    simpa [moment, atoms, Finset.sum_apply] using hm j (Nat.le_of_lt_succ j.isLt)
  funext z
  rw [V, atoms]
  simp [ha]

/-! ## Harmonic ambiguity -/

theorem area {r : ℝ} (hr : 0 < r) : volume.real (closedBall z r) = π * r ^ 2 := by
  simpa [setIntegral_const] using Potential.integral_harmonic_closedBall (z := z) hr
    (InnerProductSpace.harmonicOnNhd_const 1)

theorem far {p : ℂ → Prop} (h : ∀ᶠ z in cobounded ℂ, p z) :
    ∃ L : ℝ, ∀ z, L ≤ ‖z‖ → p z := by
  rw [← comap_norm_atTop] at h
  obtain ⟨L,-,hL⟩ := (atTop_basis.comap norm).eventually_iff.mp h
  exact ⟨L, fun _ hx => hL hx⟩

theorem slow (hi : LocallyIntegrable W) (h : W =o[cobounded ℂ] norm) :
    A W 0 =o[atTop] fun R => R ^ 3 := by
  apply IsLittleO.of_bound
  intro c hc
  have hp : 0 < c/2/π := by positivity
  obtain ⟨L,hL⟩ := far (h.bound hp)
  have ht : Tendsto (fun R : ℝ => c/2 * R ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by decide)).const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop L,
    ht.eventually (eventually_ge_atTop (A W 0 L))] with R hR hl hb
  rw [norm_of_nonneg A_nonneg, norm_of_nonneg (by positivity : 0 ≤ R ^ 3)]
  suffices A W 0 R - A W 0 L ≤ c/2 * R ^ 3 by linarith
  rw [A, A, ← setIntegral_sdiff measurableSet_closedBall (Ai hi) (closedBall_subset_closedBall hl)]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := c/2/π * R) (lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top) ?_).trans ?_
  · rintro z ⟨hz,hz'⟩
    simp only [mem_closedBall, dist_zero_right, not_le] at hz hz'
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    refine (hL z hz'.le).trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    simpa using hz
  · refine (mul_le_mul_of_nonneg_left (measureReal_mono sdiff_subset
      measure_closedBall_lt_top.ne) (by positivity)).trans_eq ?_
    rw [area hR]
    field_simp

theorem slow_thin (hi : LocallyIntegrable W) (h : W =o[cobounded ℂ] norm) (hθ : 0 < θ) :
    Thin W θ (fun R => R ^ 3) := by
  have ht : Tendsto (fun R : ℝ => (θ+1) * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  have hd := (slow hi h).comp_tendsto ht
  simp only [Function.comp_def, mul_pow] at hd
  refine IsBigO.trans_isLittleO ?_ (hd.trans_isBigO ((isBigO_refl ..).const_mul_left _))
  apply O_aux (fun _ => A_nonneg)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact A_mono hi (closedBall_subset_closedBall' (by
    rw [dist_zero_right, Complex.norm_real, norm_of_nonneg hR]
    linarith))

theorem A_congr {U : ℂ → ℝ} (he : W =ᵐ[volume] U) : A W = A U :=
  funext fun _ => funext fun _ =>
    integral_congr_ae (ae_restrict_of_ae (he.mono fun _ => congrArg abs))

theorem decay_congr {U : ℂ → ℝ} (he : W =ᵐ[volume] U) :
    Decay W θ q ↔ Decay U θ q := by
  change Thin W θ (fun R => R ^ (2-q)) ↔ Thin U θ (fun R => R ^ (2-q))
  rw [Thin, Thin, A_congr he]

theorem ambiguity {U : ℂ → ℝ} (hw : Curvature W μ) (hu : Curvature U μ)
    (hn : Normalized W) (hs : U =o[cobounded ℂ] norm) :
    ∃ b, W =ᵐ[volume] fun z => U z + b := by
  obtain ⟨θ,hθ,hd⟩ := hn.decay
  have hg := ((curvature.mp hw).sub (curvature.mp hu)).hasHarmonicRep (by
    intro z r _ _
    have h := (finite μ).total (isCompact_closedBall z r) (subset_univ _)
    rw [Potential.Mass.eval_sub h h, sub_self])
  rw [sub_eq_add_neg] at hg
  obtain ⟨g,hg,he⟩ := hg
  rw [Potential.aeOn_univ] at he
  have hi := hu.locallyIntegrable.neg
  have hc := harmonic_const hg (by
    rw [Growth, ← A_congr he]
    exact growth_add hw.locallyIntegrable hi hn.growth ⟨3, (slow hi hs.neg_left).isBigO⟩) hθ (by
    rw [Thin, ← A_congr he]
    exact thin_add hw.locallyIntegrable hi
      (hd.trans (isLittleO_pow_pow_atTop_of_lt (by decide))) (slow_thin hi hs.neg_left hθ))
  use g 0
  filter_upwards [he] with z hz
  rw [hc 0 z, ← hz, Pi.add_apply, Pi.neg_apply]
  ring

end BSDSpec.Ports.Appendix.Restore

end OAI.NumberTheory.BirchSwinnertonDyer
