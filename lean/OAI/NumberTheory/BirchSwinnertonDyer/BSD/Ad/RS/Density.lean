module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.SpeedAE

/-! # Dirichlet density and change of coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {f : ℂ → M} {z : ℂ} {s : Set ℂ}
open Complex (I)
open scoped ComplexConjugate

def frameSq (f : ℂ → M) (z v : ℂ) : ℝ :=
  (speed f z v ^ 2 + speed f z (I*v) ^ 2)/2

lemma frameSq_nonneg (f : ℂ → M) (z v : ℂ) : 0 ≤ frameSq f z v := by
  unfold frameSq; positivity

lemma dirDensity_congr {g : ℂ → M} (h : f =ᶠ[𝓝 z] g) : dirDensity f z = dirDensity g z := by
  unfold dirDensity; rw [speed_congr h]

lemma dirDensity_nonneg (f : ℂ → M) (z : ℂ) : 0 ≤ dirDensity f z :=
  Real.iSup_nonneg (fun _ ↦ frameSq_nonneg f z _)

lemma dirDensity_le {a : ℝ} (h : ∀ v, ‖v‖ = 1 → frameSq f z v ≤ a) : dirDensity f z ≤ a := by
  have : Nonempty {v : ℂ // ‖v‖ = 1} := ⟨1,norm_one⟩
  exact ciSup_le (fun v ↦ h v v.2)

namespace HasSpeed
variable (hf : HasSpeed f z)
include hf

lemma continuous_frameSq : Continuous (frameSq f z) :=
  ((hf.continuous.pow 2).add ((hf.continuous.comp (continuous_const.mul continuous_id)).pow 2)).div_const _

lemma frame_unit_le {v : ℂ} (hv : ‖v‖ = 1) : frameSq f z v ≤ dirDensity f z := by
  refine le_ciSup (f:=fun v : {v : ℂ // ‖v‖ = 1} ↦ frameSq f z v) ?_ ⟨v,hv⟩
  refine ((isCompact_sphere (0:ℂ) 1).bddAbove_image hf.continuous_frameSq.continuousOn).mono ?_
  rintro _ ⟨w,rfl⟩
  exact ⟨w,mem_sphere_zero_iff_norm.mpr w.property,rfl⟩

lemma exists_frame : ∃ v, ‖v‖ = 1 ∧ frameSq f z v = dirDensity f z := by
  obtain ⟨v,hv,h⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1,by simp⟩ hf.continuous_frameSq.continuousOn
  rw [mem_sphere_zero_iff_norm] at hv
  exact ⟨v,hv,(hf.frame_unit_le hv).antisymm (dirDensity_le fun _ hw ↦ h (mem_sphere_zero_iff_norm.mpr hw))⟩

lemma frame_smul (a : ℝ) (v : ℂ) : frameSq f z (a • v) = a^2 * frameSq f z v := by
  rw [frameSq, hf.smul,mul_smul_comm,hf.smul,mul_pow,mul_pow,sq_abs, frameSq]
  ring


lemma frame_le (v : ℂ) : frameSq f z v ≤ ‖v‖^2 * dirDensity f z := by
  rcases eq_or_ne v 0 with rfl|hv
  · simp [frameSq]
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w,hv']
  calc
    _ = ‖v‖^2 * frameSq f z w := by rw [← hf.frame_smul, show ‖v‖ • w = v from smul_inv_smul₀ hv' _]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hf.frame_unit_le hw) (sq_nonneg _)

lemma sq_le (v : ℂ) : speed f z v ^ 2 ≤ 2 * ‖v‖^2 * dirDensity f z := by
  have h := hf.frame_le v
  unfold frameSq at h; linarith [sq_nonneg (speed f z (I*v))]

lemma dir_bound {K : ℝ} (h : ∀ᶠ y in 𝓝 z, dist (f y) (f z) ≤ K * dist y z) :
    dirDensity f z ≤ K^2 := by
  have hs v (hv : ‖v‖ = 1) : speed f z v ^ 2 ≤ K^2 := by
    refine pow_le_pow_left₀ (hf.nonneg v) ?_ _
    simpa [hv] using hf.bound h v
  refine dirDensity_le fun v hv ↦ ?_
  unfold frameSq; linarith [hs v hv,hs (I*v) (by simp [hv])]


lemma dir_bound_lip {K : ℝ≥0} (hs : s ∈ 𝓝 z) (h : LipschitzOnWith K f s) :
    dirDensity f z ≤ K^2 :=
  hf.dir_bound (mem_of_superset hs fun y hy ↦ h.dist_le_mul y hy z (mem_of_mem_nhds hs))

end HasSpeed

lemma aemeasurable_dirDensity (hf : ∀ x ∈ s, LipAt f x) :
    AEMeasurable (dirDensity f) (volume.restrict s) := by
  have : Nonempty {v : ℂ // ‖v‖ = 1} := ⟨1,norm_one⟩
  let d := TopologicalSpace.denseSeq {v : ℂ // ‖v‖ = 1}
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hm : AEMeasurable (fun z ↦ ⨆ n, frameSq f z (d n)) (volume.restrict s) :=
    .iSup (fun _ ↦ (((aemeasurable_speed hf _).pow_const 2).add
      ((aemeasurable_speed hf _).pow_const 2)).div_const _)
  apply hm.congr
  filter_upwards [ae_hasSpeed_of_lip hf] with z hz
  have h n := hz.frame_unit_le (d n).property
  refine le_antisymm (ciSup_le h) (dirDensity_le fun v hv ↦ ?_)
  exact hd.induction_on (p:=fun v ↦ frameSq f z v ≤ _) ⟨v,hv⟩
    (isClosed_le (hz.continuous_frameSq.comp continuous_subtype_val) continuous_const)
    (fun n ↦ le_ciSup (f:=fun n ↦ frameSq f z (d n)) ⟨_,by rintro _ ⟨i,rfl⟩; exact h i⟩ n)


lemma HasSpeed.dir_comp {p : ℂ → ℂ} {a : ℂ} (hf : HasSpeed f (p z))
    (hp : HasDerivAt p a z) :
    dirDensity (f ∘ p) z = ‖a‖^2 * dirDensity f (p z) := by
  obtain ⟨hs,h⟩ := hf.comp_eq (hp.hasFDerivAt.restrictScalars ℝ)
  change speed (f ∘ p) z = (fun v ↦ speed f (p z) (v*a)) at h
  have he v : frameSq (f ∘ p) z v = frameSq f (p z) (v*a) := by simp [frameSq,h,mul_assoc]
  apply le_antisymm
  · refine dirDensity_le fun v hv ↦ ?_
    rw [he]
    simpa [hv] using hf.frame_le (v*a)
  · rcases eq_or_ne a 0 with rfl|ha
    · simpa using dirDensity_nonneg (f ∘ p) z
    obtain ⟨v,hv,hm⟩ := hf.exists_frame
    let w := (‖a‖ • v) / a
    have hw : ‖w‖ = 1 := by rw [norm_div,norm_smul,hv,mul_one,norm_norm,div_self (norm_ne_zero_iff.mpr ha)]
    rw [← hm, ← hf.frame_smul, ← div_mul_cancel₀ (‖a‖ • v) ha, ← he]
    exact hs.frame_unit_le hw

lemma HasSpeed.conj (hf : HasSpeed f (conj z)) :
    HasSpeed (f ∘ conj) z ∧ dirDensity (f ∘ conj) z = dirDensity f (conj z) := by
  obtain ⟨hs,h⟩ := hf.comp_eq Complex.conjCLE.hasFDerivAt
  change speed (f ∘ conj) z = (fun v ↦ speed f (conj z) (conj v)) at h

  have he v : frameSq (f ∘ conj) z v = frameSq f (conj z) (conj v) := by simp [frameSq,h,hf.neg]
  refine ⟨hs,le_antisymm (dirDensity_le fun v hv ↦ ?_) (dirDensity_le fun v hv ↦ ?_)⟩
  · rw [he]; exact hf.frame_unit_le (by simpa)
  · simpa [he] using hs.frame_unit_le (v:=conj v) (by simpa)


/-- A bound in unit directions which even holds in case of garbage speeds. -/
lemma LipAt.speed_sq_le (hf : LipAt f z) {v : ℂ} (hv : ‖v‖ = 1) :
    speed f z v ^ 2 ≤ 2 * dirDensity f z := by
  obtain ⟨K,s,hs,hK⟩ := hf
  let k := Classical.epsilon (fun _ : ℝ ↦ False)
  let C := max (K:ℝ) |k|
  have hbound (w : ℂ) (hw : ‖w‖ = 1) : speed f z w ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    by_cases h : ∃ a, Tendsto (fun t : ℝ ↦ dist (f (z+t • w)) (f z) / t)
        (𝓝[>] 0) (𝓝 a)
    · obtain ⟨a,ha⟩ := h
      rw [speed_eq ha]
      refine le_trans (le_of_tendsto ha.abs ?_) (le_max_left _ _)
      filter_upwards [(tendsto_ray z w).eventually (eventually_mem_set.mpr hs),
        self_mem_nhdsWithin] with t ht (ht' : 0 < t)
      rw [abs_of_nonneg (by positivity),div_le_iff₀ ht']
      simpa [dist_eq_norm,norm_smul,hw,abs_of_pos ht'] using hK.dist_le_mul _ ht z (mem_of_mem_nhds hs)
    · have : speed f z w = k := by
        unfold speed limUnder Filter.lim
        exact congrArg Classical.epsilon (funext fun a ↦ propext (iff_false_intro fun ha ↦ h ⟨a,ha⟩))
      rw [this]; exact le_max_right _ _

  have hf : frameSq f z v ≤ dirDensity f z := by
    refine le_ciSup (f:=fun v : {v : ℂ // ‖v‖ = 1} ↦ frameSq f z v) ⟨C^2,?_⟩ ⟨v,hv⟩
    rintro _ ⟨⟨w,hw⟩,rfl⟩
    change frameSq f z w ≤ _
    rw [frameSq]; linarith [hbound w hw,hbound (I*w) (by simp [hw])]
  rw [frameSq] at hf; linarith [sq_nonneg (speed f z (I*v))]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
