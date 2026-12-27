module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Chart

/-!
# Unfolding

From primitive row series to the integral over a strip.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

open ModularGroup (T coe_T_zpow fd)

theorem same_row {γ δ : SL(2,ℤ)} (h : γ 1 = δ 1) :
    ∃ n : ℤ, γ = T^n * δ := by
  let M := γ * δ⁻¹
  have e : M 1 = (1 : SL(2,ℤ)) 1 := by
    rw [← mul_inv_cancel δ]
    funext j
    dsimp only [M]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Matrix.mul_apply,h]
  have b : M 1 0 = 0 := congrFun e _
  have d : M 1 1 = 1 := congrFun e _
  have a := M.property
  rw [Matrix.det_fin_two,b,d,mul_zero,sub_zero,mul_one] at a
  refine ⟨M 0 1, ?_⟩
  rw [← mul_inv_eq_iff_eq_mul]
  change M = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [coe_T_zpow,a,b,d]

private theorem mem_stripe (z : ℍ) (n : ℤ) :
    T^n • z ∈ stripe ↔ z.re + n • (1:ℝ) ∈ Ioc left (left+1) := by
  change (T^n • z).re ∈ Ioc left right ↔ _
  rw [show left + 1 = right by norm_num [left,right], modular_T_zpow_smul]
  simp [add_comm]

private theorem sheet_unique {γ δ : SL(2,ℤ)} {z : ℍ} (h : γ 1 = δ 1)
    (hg : γ • z ∈ stripe) (hd : δ • z ∈ stripe) : γ = δ := by
  obtain ⟨n,rfl⟩ := same_row h
  rw [mul_smul,mem_stripe] at hg
  have hn : n = 0 := (existsUnique_add_zsmul_mem_Ioc zero_lt_one _ _).unique hg
    ((mem_stripe _ _).mp (by simpa using hd))
  rw [hn,zpow_zero,one_mul]

private theorem sheet_choice (z : ℍ) (r : Row) :
    ∃ γ : grp, γ.val 1 = r.val ∧ γ.val • z ∈ stripe := by
  obtain ⟨n,hn⟩ := (existsUnique_add_zsmul_mem_Ioc zero_lt_one (stair r • z).re left).exists
  have bot : (T^n * stair r) 1 = r.val := by
    funext j
    simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,coe_T_zpow]
    simpa using congrFun (stair_bottom r) j
  refine ⟨⟨_, gamma0_iff.mpr ?_⟩, bot, ?_⟩
  · rw [bot]; exact r.property.2
  · change (T^n * stair r) • z ∈ stripe
    rw [mul_smul,mem_stripe]
    exact hn

variable {F g : ℍ → ℂ}

private theorem sheet_series (hp : Period 1 g) {z : ℍ} {v : ℂ}
    (hs : HasSum (fun r => g (stair r • z)) v) :
    HasSum (fun γ : grp => stripe.indicator g (γ.val • z)) v := by
  choose p he hsht using sheet_choice z
  have hi : Function.Injective p := by
    intro r s h
    exact Subtype.ext (by rw [← he r, ← he s, h])
  rw [← hi.hasSum_iff]
  · refine hs.congr_fun (fun r => ?_)
    rw [Function.comp_apply, indicator_of_mem (hsht r)]
    obtain ⟨n,en⟩ := same_row ((he r).trans (stair_bottom r).symm)
    rw [en,mul_smul,modular_T_zpow_smul]
    simpa only [mul_one] using hp.int_mul n (stair r • z)
  · intro γ hg
    apply indicator_of_notMem
    intro h
    let r : Row := ⟨γ.val 1,ModularGroup.bottom_row_coprime _,gamma0_iff.mp γ.property⟩
    exact hg ⟨r,Subtype.ext (sheet_unique (he r) (hsht r) h)⟩

private theorem trace_series (hp : Period 1 g)
    (hs : ∀ z : ℍ, HasSum (fun r => g (stair r • z)) (2 * F z))
    (z : ℍ) (hsum : Summable (fun γ : SL(2,ℤ) => stripe.indicator g (γ • z))) :
    (∑' γ : SL(2,ℤ), stripe.indicator g (γ • z)) = 2 * chorus 0 F z := by
  let e := (Equiv.prodComm _ _).trans belt
  have k := e.hasSum_iff.mpr hsum.hasSum
  rw [chorus_zero,Finset.mul_sum]
  refine HasSum.unique (k.prod_fiberwise ?_) (hasSum_fintype _)
  intro q
  change HasSum (fun γ : grp => stripe.indicator g ((γ.val * shard q) • z)) _
  simp only [mul_smul]
  exact sheet_series hp (hs _)

scoped instance cnt : Countable SL(2,ℤ) := by
  change Countable {M : Matrix (Fin 2) (Fin 2) ℤ // M.det = 1}
  let : Countable (Matrix (Fin 2) (Fin 2) ℤ) := by
    change Countable (Fin 2 → Fin 2 → ℤ)
    infer_instance
  infer_instance

private theorem mp (γ : SL(2,ℤ)) :
    MeasurePreserving (fun z : ℍ => γ • z) volume volume :=
  measurePreserving_smul (γ.mapGL ℝ) volume

private theorem embed (γ : SL(2,ℤ)) : MeasurableEmbedding (fun z : ℍ => γ • z) := by
  let e : ℍ ≃ᵐ ℍ :=
    { MulAction.toPerm γ with
      measurable_toFun := (mp γ).measurable
      measurable_invFun := (mp γ⁻¹).measurable }
  exact e.measurableEmbedding

private theorem multi_pre :
    ∀ᵐ z : ℍ, (∑' γ : SL(2,ℤ), fd.indicator (fun _ => (1 : ENNReal)) (γ • z)) = 2 := by
  have h (γ : SL(2,ℤ)) := (mp γ).quasiMeasurePreserving.ae ae_inner
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨γ,hγ⟩ := ModularGroup.exists_smul_mem_fd z
  have hg := hz γ hγ
  classical
  have e : γ ≠ -γ := by
    intro eq
    have : (1 : SL(2,ℤ)) = -1 := by
      simpa using congrArg (· * γ⁻¹) eq
    exact absurd (congrArg (fun δ : SL(2,ℤ) => δ 0 0) this) (by decide)
  rw [tsum_eq_sum (s := {γ,-γ})]
  · rw [Finset.sum_pair e,ModularGroup.SL_neg_smul,indicator_of_mem hγ]
    norm_num
  · intro δ hd
    apply indicator_of_notMem
    intro hm
    have hdm : (δ * γ⁻¹) • (γ • z) ∈ fd := by
      rwa [mul_smul,inv_smul_smul]
    apply hd
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hg hdm with h|h
    · simp [mul_inv_eq_one.mp h]
    · have : δ = -γ := by simpa using mul_inv_eq_iff_eq_mul.mp h
      simp [this]

private theorem sum_map :
    Measure.sum (fun γ : SL(2,ℤ) =>
      (volume.restrict fd).map (fun z : ℍ => γ • z)) =
    (2 : ENNReal) • (volume : Measure ℍ) := by
  let p (γ : SL(2,ℤ)) := (fun z : ℍ => γ⁻¹ • z) ⁻¹' fd
  have hp (γ) : MeasurableSet (p γ) :=
    (mp γ⁻¹).measurable ModularGroup.isClosed_fd.measurableSet
  ext s hs
  rw [Measure.sum_apply _ hs]
  calc
    _ = ∑' γ, ∫⁻ z in s, (p γ).indicator (fun _ => 1) z := by
      refine tsum_congr fun γ => ?_
      have e : (fun z : ℍ => γ • z) '' fd = p γ := by
        ext z
        simp [p,smul_eq_iff_eq_inv_smul]
      rw [((mp γ).restrict_image_emb (embed γ) fd).map_eq, e, Measure.restrict_apply hs,
        lintegral_indicator (hp γ), setLIntegral_one, Measure.restrict_apply (hp γ), inter_comm]
    _ = ∫⁻ _z in s, (2 : ENNReal) := by
      rw [← lintegral_tsum (fun γ => (measurable_const.indicator (hp γ)).aemeasurable)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae multi_pre] with z hz
      rw [← hz]
      exact (Equiv.inv SL(2,ℤ)).tsum_eq (fun γ =>
        fd.indicator (fun _ => (1 : ENNReal)) (γ • z))
    _ = _ := by simp

open scoped ENNReal

theorem periodize {J : ℍ → ℂ} (hJ : Integrable J) (mJ : Measurable J) :
    (∀ᵐ z ∂volume.restrict fd, Summable (fun γ : SL(2,ℤ) => J (γ • z))) ∧
    IntegrableOn (fun z => ∑' γ : SL(2,ℤ), J (γ • z)) fd ∧
    (∫ z in fd, ∑' γ : SL(2,ℤ), J (γ • z)) = 2 * ∫ z, J z := by
  let μ (γ : SL(2,ℤ)) := (volume.restrict fd).map (fun z : ℍ => γ • z)
  have sμ : Measure.sum μ = (2 : ENNReal) • volume := sum_map
  have h : Integrable J (Measure.sum μ) := sμ.symm ▸ hJ.smul_measure (by norm_num)
  have hm (γ : SL(2,ℤ)) : Measurable (fun z => J (γ • z)) := mJ.comp (embed γ).measurable
  have hw : (∑' γ : SL(2,ℤ), ∫⁻ z in fd, ‖J (γ • z)‖ₑ) < ∞ := by
    have hh := h.hasFiniteIntegral
    rw [HasFiniteIntegral,lintegral_sum_measure] at hh
    exact lt_of_eq_of_lt (tsum_congr (fun γ =>
      ((embed γ).lintegral_map (fun z => ‖J z‖ₑ)).symm)) hh
  have ht : (∫⁻ z in fd, ∑' γ : SL(2,ℤ), ‖J (γ • z)‖ₑ) < ∞ := by
    rwa [lintegral_tsum (fun γ => (hm γ).enorm.aemeasurable)]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [ae_lt_top'
      (Measurable.tsum (fun γ => (hm γ).enorm)).aemeasurable ht.ne] with z hz
    exact Summable.of_norm (by simpa using ENNReal.summable_toReal hz.ne)
  · exact ⟨(Measurable.tsum hm).aestronglyMeasurable,
      (lintegral_mono (fun z => enorm_tsum_le_tsum_enorm)).trans_lt ht⟩
  · rw [integral_tsum (fun γ => (hm γ).aestronglyMeasurable) hw.ne]
    calc
      _ = ∫ z, J z ∂Measure.sum μ := by
        rw [integral_sum_measure h]
        exact tsum_congr (fun γ => ((embed γ).integral_map J).symm)
      _ = _ := by rw [sμ,integral_smul_measure]; simp [Complex.real_smul]

theorem unfolding (hF : Continuous F)
    (hg : Continuous g) (hp : Period 1 g) (hi : IntegrableOn g stripe)
    (hs : ∀ z : ℍ, HasSum (fun r : Row => g (stair r • z)) (2 * F z)) :
    Tendsto (fun T => trunc T F) atTop
      (𝓝 (∫ t : ℝ in Ioi 0, band t g / (t : ℂ)^2)) := by
  have m : MeasurableSet stripe := continuous_re.measurable measurableSet_Ioc
  obtain ⟨ha,hb,hc⟩ := periodize (hi.integrable_indicator m) (hg.measurable.indicator m)
  have e : (fun z => ∑' γ : SL(2,ℤ), stripe.indicator g (γ • z))
      =ᵐ[volume.restrict fd] fun z => 2 * chorus 0 F z :=
    ha.mono (fun z hz => trace_series hp hs z hz)
  rw [integral_indicator m, integral_congr_ae e, integral_const_mul] at hc
  rw [← integral_stripe hi, ← mul_left_cancel₀ (by norm_num) hc]
  have ht : (⋃ T, tile T) = fd := by
    ext z
    rw [mem_iUnion]
    exact ⟨fun ⟨_,h⟩ => h.1, fun h => ⟨_,h,le_refl _⟩⟩
  simp only [trunc_eq hF, ← ht]
  apply tendsto_setIntegral_of_monotone (fun T => (tile_compact T).measurableSet) tile_mono
  rw [ht]
  simpa [IntegrableOn] using ((hb.integrable.congr e).const_mul ((2:ℂ)⁻¹))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
