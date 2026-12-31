module

public import OAI.Analysis.Langlands.Square.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
Polar integration, using rays through the square.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace OAI.Analysis.Langlands.Square

def sector (i : Face) : Set ℂ := {z | |proj (i+1) z| < proj i z}

lemma isOpen_sector (i : Face) : IsOpen (sector i) :=
  isOpen_lt (continuous_proj _).abs (continuous_proj _)

lemma rot_mem_sector (i : Face) (z : ℂ) : rot i z ∈ sector i ↔ |z.im| < z.re := by
  simp [sector, proj_next_rot]

lemma ray_mem_sector {a : Angle} (ha : a ∈ arcOpen) {r : ℝ} (hr : 0 < r) :
    ray (a,r) ∈ sector a.1 := by
  change |proj (a.1+1) (r • dir a)| < proj a.1 (r • dir a)
  rwa [proj_smul, proj_smul, abs_mul, abs_of_pos hr, proj_next_dir, proj_dir,
    mul_lt_mul_iff_right₀ hr, ← mem_arcOpen]

lemma proj_pos_of_sector {z : ℂ} {i : Face} (hz : z ∈ sector i) : 0 < proj i z :=
  lt_of_le_of_lt (abs_nonneg _) hz

lemma D_eq_of_sector {z : ℂ} {i : Face} (hz : z ∈ sector i) : D z = proj i z := by
  rw [D_eq_max i, abs_of_pos (proj_pos_of_sector hz)]
  exact max_eq_left (le_of_lt hz)

lemma sector_unique {z : ℂ} {i j : Face} (h : z ∈ sector i) (k : z ∈ sector j) :
    i = j := by
  by_contra hne
  have cases : ∀ i j : Face, i ≠ j → j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 := by decide
  have e := (D_eq_of_sector h).symm.trans (D_eq_of_sector k)
  have hi := proj_pos_of_sector h
  change |proj (i+1) z| < proj i z at h
  rw [abs_lt] at h
  rcases cases i j hne with rfl | rfl | rfl
  · exact (h.2.ne e.symm)
  · rw [proj_add_two] at e; linarith
  · rw [proj_add_two] at e; linarith

private def cart (i : Face) (x : ℝ × ℝ) := rot i ⟨x.1, x.2⟩

private lemma vol_cart (i : Face) : MeasurePreserving (cart i) (volume.prod volume) volume :=
  (rot i).measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm

lemma ae_sector : ∀ᵐ z : ℂ ∂volume, ∃ i, z ∈ sector i := by
  have h (i : Face) : ∀ᵐ z : ℂ ∂volume, |proj (i+1) z| ≠ proj i z := by
    have hm := (vol_cart i).measurable
    have hs : MeasurableSet {z : ℂ | |proj (i+1) z| ≠ proj i z} :=
      (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl
    rw [← (vol_cart i).map_eq, ae_map_iff hm.aemeasurable hs,
      Measure.ae_prod_iff_ae_ae (by exact hm hs)]
    apply Eventually.of_forall
    intro x
    simp only [cart, proj_next_rot, proj_rot]
    have n (a : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ a := by simp [ae_iff]
    filter_upwards [n x, n (-x)] with y hy hy'
    rcases abs_choice y with h | h
    · rwa [h]
    · rw [h]
      exact fun e => hy' (neg_eq_iff_eq_neg.mp e)
  filter_upwards [ae_all_iff.mpr h] with z hz
  obtain ⟨i, hi⟩ := exists_proj_eq_D z
  exact ⟨i, lt_of_le_of_ne ((abs_proj_le (i+1) z).trans_eq hi.symm) (hz i)⟩

lemma lintegral_sector (i : Face) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z in sector i, f z =
      ∫⁻ t in Icc (-1) 1, ∫⁻ r in Ioi 0, ENNReal.ofReal r * f (ray ((i,t),r)) := by
  have hs := (isOpen_sector i).measurableSet
  have hg := hf.indicator hs
  have hm := (vol_cart i).measurable
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, lintegral_lintegral_swap (by fun_prop),
    ← lintegral_indicator hs, ← (vol_cart i).lintegral_comp hg,
    lintegral_prod _ (by exact (hg.comp hm).aemeasurable), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hr, ← lintegral_indicator measurableSet_Ioo]
    change 0 < r at hr
    conv_lhs => rw [← Real.smul_map_volume_mul_left hr.ne', lintegral_smul_measure,
      lintegral_map (by exact hg.comp (hm.comp (by fun_prop))) (by fun_prop)]
    rw [smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos hr]
    refine lintegral_congr fun t => ?_
    have hi : cart i (r,r*t) ∈ sector i ↔ t ∈ Ioo (-1) 1 := by
      rw [cart, rot_mem_sector]
      change |r*t| < r ↔ _
      rw [abs_mul, abs_of_pos hr, mul_lt_iff_lt_one_right hr, abs_lt]
      rfl
    by_cases ht : t ∈ Ioo (-1) 1
    · rw [indicator_of_mem (hi.mpr ht), indicator_of_mem ht, cart, ray, dir, ← map_smul]
      congr 3
      apply Complex.ext <;> simp
    · rw [indicator_of_notMem (hi.not.mpr ht), indicator_of_notMem ht, mul_zero]
  · have hz (t : ℝ) : cart i (r,t) ∉ sector i := by
      rw [cart, rot_mem_sector]
      exact fun h => hr ((abs_nonneg _).trans_lt h)
    rw [indicator_of_notMem hr]
    simp [hz]

/-- The underlying length measure on the four edges. -/
def perimeter : Measure Angle := Measure.count.prod (volume.restrict (Icc (-1) 1))

instance : IsFiniteMeasure perimeter := by unfold perimeter; infer_instance

lemma ae_perimeter : ∀ᵐ a ∂perimeter, a ∈ arc :=
  (Measure.quasiMeasurePreserving_snd (μ := Measure.count) (ν := volume.restrict (Icc (-1) 1))).ae
    (ae_restrict_mem measurableSet_Icc) |>.mono (fun _ h => ⟨trivial, h⟩)

lemma angles_eq : angles = perimeter.withDensity (fun a => ENNReal.ofReal (density a.2)) :=
  prod_withDensity_right (g := fun t => ENNReal.ofReal (density t)) (by fun_prop)

lemma lintegral_ray {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z =
      ∫⁻ a, ∫⁻ r in Ioi 0, ENNReal.ofReal r * f (ray (a,r)) ∂volume ∂perimeter := by
  have he : (⋃ i, sector i) =ᵐ[volume] univ := by
    filter_upwards [ae_sector] with z hz
    exact propext ⟨fun _ => trivial, fun _ => mem_iUnion.mpr hz⟩
  rw [← setLIntegral_univ, ← Measure.restrict_congr_set he,
    lintegral_iUnion (fun i => (isOpen_sector i).measurableSet)
      (fun _ _ h => disjoint_left.mpr fun _ hi hj => h (sector_unique hi hj)),
    perimeter, lintegral_prod _ (by fun_prop), lintegral_count]
  exact tsum_congr fun i => lintegral_sector i hf

end OAI.Analysis.Langlands.Square
