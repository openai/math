module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Tilt
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Faces
public import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
open MeasureTheory Filter ProbabilityTheory
open scoped Topology RealInnerProductSpace

variable {ι : Type} [Fintype ι]

def Sector.normals (K : Sector ι) := K.faces.image (dual ι)

@[simp] theorem Sector.zero_notMem_normals (K : Sector ι) : 0 ∉ K.normals := by
  simp [Sector.normals]

/-- Sites corresponding to fixed functionals and steep cone walls. -/
def camp (K : Sector ι) (t : ℝ) (U : Finset (Face ι)) : Finset (Space ι) :=
  K.normals.image (t • ·) ∪ U.image (dual ι)

theorem tilt_homogeneous (K : Sector ι) (H : Mom ι → ℝ) (hH : Continuous H)
    (hn : ∀ p, 0 ≤ H p) (hsm : ∀ p, ∀ r : ℝ, 0 ≤ r → H (r • p) = r * H p) :
    (∫ x in (K : Set (Slope ι)), H (dir x) ∂angular ι) =
      rootTau * ∫ p, K.cone.indicator H (mom ι p) ∂stdGaussian (Space ι) := by
  rw [← integral_indicator (show MeasurableSet (K : Set (Slope ι)) from K.compact.measurableSet),
    ← integral_const_mul, integral_eq_lintegral_of_nonneg_ae,
    integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    rw [tilt]
    · refine lintegral_congr fun p => ?_
      by_cases hp : 0 < mom ι p none
      · by_cases h : mom ι p ∈ K.cone
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem
            (show slope _ ∈ (K : Set (Slope ι)) from (Sector.cone_iff hp).mp h)]
          rw [← ENNReal.ofReal_mul (mul_nonneg rootTau_pos.le (show 0 ≤ p.fst from hp.le)),
            mul_assoc, ← hsm _ _ (show 0 ≤ p.fst from hp.le), ← mom_none, smul_dir_slope hp.ne']
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
            (show slope _ ∉ (K : Set (Slope ι)) from (Sector.cone_iff hp).not.mp h)]
          simp
      · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos rootTau_pos.le
          (show p.fst ≤ 0 from not_lt.mp hp))]
        by_cases h : mom ι p ∈ K.cone
        · have H0 : H 0 = 0 := by simpa using hsm 0 0 le_rfl
          rw [Set.indicator_of_mem h, Sector.eq_zero h ((not_lt.mp hp).antisymm (Sector.nonneg h))]
          simp [H0]
        · rw [Set.indicator_of_notMem h]
          simp
    · exact ((hH.comp continuous_dir).measurable.indicator K.compact.measurableSet).ennreal_ofReal
  · exact .of_forall fun p => mul_nonneg rootTau_pos.le (Set.indicator_nonneg (fun p _ => hn p) _)
  · exact (measurable_const.mul
      ((hH.measurable.indicator K.cone_closed.measurableSet).comp
        (mom ι).continuous.measurable)).aestronglyMeasurable
  · exact .of_forall (Set.indicator_nonneg (fun p _ => hn _))
  · exact (((hH.comp continuous_dir).measurable).indicator K.compact.measurableSet).aestronglyMeasurable

variable {U V : Finset (Face ι)}

/-- Pointwise maximum of a nonempty collection of functionals. -/
def faceTop (U : Finset (Face ι)) (p : Mom ι) : ℝ := ⨆ f : U, f.val p

theorem faceTop_le (hU : U.Nonempty) (p) (z : ℝ) :
    faceTop U p ≤ z ↔ ∀ f ∈ U, f p ≤ z := by
  have : Nonempty (↥U) := hU.to_subtype
  simp [faceTop, ciSup_le_iff (Finite.bddAbove_range _)]

theorem faceTop_mono (hU : U.Nonempty) (h : U ⊆ V) (p) : faceTop U p ≤ faceTop V p :=
  (faceTop_le hU ..).mpr fun _ hf => (faceTop_le (hU.mono h) ..).mp le_rfl _ (h hf)

theorem faceTop_smul (hU : U.Nonempty) (p) {r : ℝ} (hr : 0 ≤ r) :
    faceTop U (r • p) = r * faceTop U p := by
  have : Nonempty (↥U) := hU.to_subtype
  simp [faceTop, Real.mul_iSup_of_nonneg hr]

theorem faceTop_image (hU : U.Nonempty) (p : Space ι) :
    faceTop U (mom ι p) = support (U.image (dual ι)) p := by
  exact eq_of_forall_ge_iff fun z => by
    simp only [Finset.forall_mem_image, dual_inner, faceTop_le hU, support_le (hU.image (dual ι))]

theorem faceTop_sup (hU : U.Nonempty) (p) : faceTop U p = U.sup' hU (· p) :=
  eq_of_forall_ge_iff fun z => by simp [faceTop_le hU]

theorem continuous_faceTop (hU : U.Nonempty) : Continuous (faceTop U) := by
  simp_rw [show faceTop U = _ from funext (faceTop_sup hU)]
  exact .finset_sup'_apply _ fun _ _ => ContinuousLinearMap.continuous _

variable (K : Sector ι)

theorem camp_nonempty (t U) : (camp K t U).Nonempty :=
  ((K.faces_nonempty.image _).image _).mono Finset.subset_union_left

private theorem max_support {t : ℝ} (ht : 0 ≤ t) (hU : U.Nonempty) (p) :
    support (camp K t U) p = max (t * faceTop K.faces (mom ι p)) (faceTop U (mom ι p)) := by
  rw [← faceTop_smul K.faces_nonempty _ ht]
  refine eq_of_forall_ge_iff fun z => ?_
  rw [support_le (camp_nonempty ..)]
  simp only [camp, Sector.normals, Finset.forall_mem_union, Finset.forall_mem_image,
    real_inner_smul_left, dual_inner, max_le_iff, faceTop_le K.faces_nonempty, faceTop_le hU,
    map_smul, smul_eq_mul]

private theorem away :
    ∀ᵐ p ∂stdGaussian (Space ι), faceTop K.faces (mom ι p) ≠ 0 := by
  have ae : ∀ᵐ p ∂stdGaussian (Space ι), ∀ n ∈ K.normals, ⟪n,p⟫ ≠ 0 :=
    (eventually_all_finset _).mpr fun n hn => projection_ae (by rintro rfl; simp at hn)
  filter_upwards [ae] with p h
  obtain ⟨n,hn,e⟩ := attains (K.faces_nonempty.image (dual ι)) p
  rw [faceTop_image K.faces_nonempty, e]
  exact h _ hn

/-- Horizon width difference: on the cone interior the walls fall to
minus infinity, leaving only the fixed functionals; outside, they
overwhelm the fixed functionals so we see no difference. Boundary
negligible; `tilt_homogeneous` converts Gaussian integral to angular. -/
theorem width_limit (hU : U.Nonempty) (h : U ⊆ V) :
    Tendsto (fun t => gwidth (camp K t V) - gwidth (camp K t U)) atTop
      (𝓝 (∫ x in (K : Set (Slope ι)), faceTop V (dir x) - faceTop U (dir x) ∂angular ι)) := by
  have hV := hU.mono h
  rw [tilt_homogeneous K (fun p => faceTop V p - faceTop U p)
    ((continuous_faceTop hV).sub (continuous_faceTop hU))
    (fun p => sub_nonneg.mpr (faceTop_mono hU h p))
    (fun p r hr => by rw [faceTop_smul hV _ hr, faceTop_smul hU _ hr, mul_sub])]
  simp_rw [width_eq, ← mul_sub, ← integral_sub (integrable _) (integrable _)]
  apply Tendsto.const_mul
  apply tendsto_integral_filter_of_dominated_convergence
    (fun p => faceTop V (mom ι p) - faceTop U (mom ι p))
  · exact .of_forall fun _ => ((integrable _).sub (integrable _)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with t ht
    apply Eventually.of_forall
    intro p
    rw [max_support K ht hV, max_support K ht hU, Real.norm_eq_abs]
    have := faceTop_mono hU h (mom ι p)
    rw [abs_of_nonneg (sub_nonneg.mpr (max_le_max le_rfl this)), sub_le_iff_le_add,
      max_le_iff]
    exact ⟨(le_max_left ..).trans (le_add_of_nonneg_left (sub_nonneg.mpr this)),
      (sub_add_cancel ..).symm.le.trans (add_le_add le_rfl (le_max_right ..))⟩
  · simp_rw [faceTop_image hV, faceTop_image hU]
    exact (integrable _).sub (integrable _)
  · filter_upwards [away K] with p hp
    apply tendsto_const_nhds.congr'
    have equivalence : mom ι p ∈ K.cone ↔ faceTop K.faces (mom ι p) ≤ 0 := by
      rw [Sector.cone_faces, faceTop_le K.faces_nonempty]
    rcases hp.lt_or_gt with hn|hn
    · rw [Set.indicator_of_mem (equivalence.mpr hn.le)]
      filter_upwards [eventually_ge_atTop 0,
        eventually_ge_atTop (faceTop U (mom ι p) / faceTop K.faces (mom ι p))] with t ht ht'
      have hm := (div_le_iff_of_neg hn).mp ht'
      rw [max_support K ht hV, max_support K ht hU,
        max_eq_right (hm.trans (faceTop_mono hU h _)), max_eq_right hm]
    · rw [Set.indicator_of_notMem (equivalence.not.mpr hn.not_ge)]
      filter_upwards [eventually_ge_atTop 0,
        eventually_ge_atTop (faceTop V (mom ι p) / faceTop K.faces (mom ι p))] with t ht ht'
      have hm := (div_le_iff₀ hn).mp ht'
      rw [max_support K ht hV, max_support K ht hU, max_eq_left hm,
        max_eq_left ((faceTop_mono hU h _).trans hm), sub_self]

end OAI.NumberTheory.EllipticRank.Wind
