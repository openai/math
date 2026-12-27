module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Disk.Budget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Chart
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Growth
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open Set Metric MeasureTheory Filter
open scoped ENNReal Topology

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound BSDSpec.Ports.Disk

namespace Blue

/-- A parabolic wall centered on height Y, offset by g−b. -/
def wall (Y b g : ℝ) : Set ℂ :=
  {z | g - b + √|z.im-Y| / 20 ≤ z.re}

def Wall (μ : Measure ℂ) : Prop :=
  ∃ P : Growth, ∀ Y b g : ℝ, 0 ≤ b → 0 ≤ g →
    μ (wall Y b g) ≤ ENNReal.ofReal (P (b + ell Y) / (1 + g)^4)

def Disk (μ : Measure ℂ) (d : ℕ) : Prop :=
  ∃ (P : Growth) (C : ℝ), 0 ≤ C ∧
    ∀ Y R : ℝ, 1 ≤ R → P (ell Y) ≤ R →
      μ (closedBall ((Y : ℂ) * Complex.I) R) ≤ ENNReal.ofReal (C * R ^ d)

end Blue

/-- A bound on parabolic walls plus a precise degree bound on disks. -/
structure Blue (μ : Measure ℂ) (d : ℕ) : Prop where
  wall_bound : Blue.Wall μ
  disk_bound : Blue.Disk μ d

namespace Blue

variable {μ ν : Measure ℂ} {d : ℕ}

lemma zero : Blue 0 d :=
  ⟨⟨0,by simp⟩, ⟨0,0,le_rfl,by simp⟩⟩

lemma add (h : Blue μ d) (k : Blue ν d) : Blue (μ + ν) d := by
  obtain ⟨⟨P,hP⟩,Q,C,hC,hQ⟩ := h
  obtain ⟨⟨P',hP'⟩,Q',C',hC',hQ'⟩ := k
  refine ⟨⟨P+P',fun Y b g hb hg => ?_⟩,Q+Q',C+C',by positivity,fun Y R hR h => ?_⟩
  · rw [Measure.add_apply, Growth.add_apply, add_div,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hP Y b g hb hg) (hP' Y b g hb hg)
  · rw [Growth.add_apply] at h
    rw [Measure.add_apply, add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (hQ Y R hR ((le_add_of_nonneg_right (Q'.nonneg _)).trans h))
      (hQ' Y R hR ((le_add_of_nonneg_left (Q.nonneg _)).trans h))

lemma sum {ι : Type*} {s : Finset ι} {μ : ι → Measure ℂ}
    (h : ∀ i ∈ s, Blue (μ i) d) : Blue (∑ i ∈ s, μ i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (d := d)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

lemma smul (h : Blue μ d) {c : ℝ≥0∞} (hc : c ≠ ∞) : Blue (c • μ) d := by
  obtain ⟨⟨P,hP⟩,Q,C,hC,hQ⟩ := h
  refine ⟨⟨Growth.const c.toReal * P,fun Y b g hb hg => ?_⟩,Q,c.toReal*C,
    by positivity,fun Y R hR h => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, Growth.mul_apply, Growth.const_apply,
      abs_of_nonneg (by positivity), mul_div_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hc]
    gcongr; exact hP Y b g hb hg
  · rw [Measure.smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal hc]
    gcongr; exact hQ Y R hR h

lemma wall_measurableSet (Y b g) : MeasurableSet (wall Y b g) :=
  (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

lemma conj (h : Blue μ d) : Blue (Measure.map (starRingEnd ℂ) μ) d := by
  have hc := Complex.continuous_conj.measurable
  obtain ⟨⟨P,hP⟩,Q,C,hC,hQ⟩ := h
  refine ⟨⟨P,fun Y b g hb hg => ?_⟩,Q,C,hC,fun Y R hR h => ?_⟩
  · have he : (starRingEnd ℂ) ⁻¹' wall Y b g = wall (-Y) b g := by
      ext z
      simp [wall, sub_eq_add_neg]
      rw [show -z.im + -Y = -(z.im + Y) by ring, abs_neg]
    rw [Measure.map_apply hc (wall_measurableSet ..), he]
    simpa using hP (-Y) b g hb hg
  · rw [Measure.map_apply hc measurableSet_closedBall]
    refine le_trans (measure_mono ?_) (hQ (-Y) R hR (by simpa))
    intro z hz
    simp only [mem_preimage,mem_closedBall] at *
    rw [← Complex.dist_conj_conj]
    simpa

lemma zero_dirac : Blue (Measure.dirac (0 : ℂ)) d := by
  refine ⟨⟨(1+Growth.id)^4,fun Y b g hb hg => ?_⟩,0,1,le_of_lt zero_lt_one,
    fun Y R hR _ => ?_⟩
  · by_cases h : 0 ∈ wall Y b g
    · rw [Measure.dirac_apply_of_mem h, ENNReal.one_le_ofReal,
        one_le_div (by positivity)]
      simp [wall] at h
      simp only [Growth.pow_apply, Growth.add_apply, Growth.one_apply, Growth.id_apply]
      gcongr
      exact le_max_of_le_right (by linarith [Real.sqrt_nonneg |Y|, ell_nonneg Y])
    · simp [Measure.dirac_apply,h]
  · refine le_trans (measure_mono (subset_univ _)) ?_
    rw [Measure.dirac_apply_of_mem (mem_univ _), ENNReal.one_le_ofReal, one_mul]
    exact one_le_pow₀ hR

open Budget

lemma translated_subset_wall (x : ℂ) {a : ℝ} (ha : 0 ≤ a) :
    translated x a ⊆ wall x.im (3 + max 0 (-x.re)) (a/2) := by
  rintro _ ⟨t,ht : a < t.re,rfl⟩
  have him : √|(Chart.phi t).im| ≤ 4 * √(1 + ‖t‖) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,(Complex.abs_im_le_norm _).trans
      ((Chart.norm_phi_le t).trans (by gcongr; norm_num))⟩
  change _ + √|(x + Chart.phi t).im - x.im| / 20 ≤ (x + Chart.phi t).re
  rw [Complex.add_im, Complex.add_re, add_sub_cancel_left]
  linarith [Chart.re_phi_lower t, Chart.sqrt_le_re_phi (ha.trans ht.le),
    le_max_right 0 (-x.re), Real.sqrt_nonneg (1 + ‖t‖)]

lemma strip_subset_wall (a Y H : ℝ) :
    strip a Y H ⊆ wall Y (max 0 (-a) + √H) 0 := by
  rintro z ⟨hz,h⟩
  simp only [wall,_root_.Set.mem_ofPred]
  linarith [Real.sqrt_le_sqrt h, le_max_right 0 (-a), Real.sqrt_nonneg H]

lemma far_subset_wall (z : ℂ) (hz : 1 ≤ z.re) :
    closedBall z (z.re/2) ⊆ wall z.im 0 (z.re/4) := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have hw' := abs_le.mp ((Complex.abs_re_le_norm _).trans hw)
  have hi : √|w.im - z.im| ≤ z.re :=
    (Real.sqrt_le_left (by positivity)).mpr
      ((Complex.abs_im_le_norm (w-z)).trans (hw.trans (by nlinarith)))
  rw [Complex.sub_re] at hw'
  simp only [wall,_root_.Set.mem_ofPred]
  linarith

lemma logSize_ge (Y : ℝ) : 1 + ell Y ≤ logSize Y := by
  unfold logSize ell
  gcongr; norm_num

private lemma shift (P : Growth) :
    ∃ D σ, 1 ≤ D ∧ ∀ x y, 1 ≤ y → x ≤ 3+y → P x ≤ D * y ^ (σ:ℕ) := by
  obtain ⟨σ,h⟩ := P.power
  refine ⟨6^σ,σ,one_le_pow₀ (by norm_num),fun x y hy hxy => (P.mono hxy).trans
    ((h (3+y) (by positivity)).trans ?_)⟩
  rw [← mul_pow]
  gcongr
  linarith

lemma locallyFinite (h : Blue μ d) : IsLocallyFiniteMeasure μ := by
  obtain ⟨P,C,_,h⟩ := h.disk_bound
  constructor; intro z
  let R := ‖z‖ + 1 + P (ell 0)
  specialize h 0 R (by unfold R; linarith [norm_nonneg z,P.nonneg (ell 0)])
    (le_add_of_nonneg_left (by positivity))
  refine ⟨_,closedBall_mem_nhds_of_mem ?_,h.trans_lt ENNReal.ofReal_lt_top⟩
  simp [R]
  linarith [P.nonneg 0]

lemma budget (h : Blue μ d) : Budget μ d := by
  refine ⟨h.locallyFinite,?_⟩
  obtain ⟨⟨P,hP⟩,Q,C,hC,hQ⟩ := h
  obtain ⟨D,σ,hD,h⟩ := shift (Growth.const 16 * P + Q)
  let K := D + C
  have hDK : D ≤ K := le_add_of_nonneg_right hC
  have hK := hD.trans hDK
  have sh (Y b y) (hy : 1 ≤ y) (hy' : b + logSize Y ≤ 3 + y) :
      16 * P (b + ell Y) + Q (b + ell Y) ≤ K * y^σ := by
    specialize h (b + ell Y) y hy (by linarith [logSize_ge Y])
    simp only [Growth.add_apply, Growth.mul_apply, Growth.const_apply,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 16)] at h
    exact h.trans (by gcongr)
  have ly (Y) : 1 ≤ logSize Y := by linarith [logSize_ge Y, ell_nonneg Y]
  have raw (Y) : 16 * P (ell Y) + Q (ell Y) ≤ K * logSize Y ^ σ := by
    simpa using sh Y 0 (logSize Y) (ly Y) (by linarith)
  refine ⟨K,σ,hK,?_,?_,?_,?_⟩
  · intro Y R hR
    have r := (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (ly Y))).trans hR
    refine (hQ Y R r ((le_add_of_nonneg_left (by positivity)).trans
      ((raw Y).trans hR))).trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · intro x a ha
    let b := 3 + max 0 (-x.re)
    have hy : 1 ≤ leftSize x := (ly x.im).trans (le_add_of_nonneg_right (by positivity))
    have e : 16 * P (b + ell x.im) ≤ K * leftSize x ^ σ :=
      (le_add_of_nonneg_right (Q.nonneg _)).trans
        (sh _ _ _ hy (by unfold b leftSize; linarith))
    refine (measure_mono (translated_subset_wall x ha)).trans
      ((hP x.im b _ (by unfold b; positivity) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal ?_))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right e (by positivity))
    rw [mul_comm 16, mul_assoc, show (16:ℝ) = 2^4 by norm_num, ← mul_pow]
    gcongr
    linarith
  · intro a Y H _
    let b := max 0 (-a) + √H
    have hb : 0 ≤ b := by unfold b; positivity
    refine (measure_mono (strip_subset_wall a Y H)).trans
      ((hP Y b _ hb le_rfl).trans (ENNReal.ofReal_le_ofReal ?_))
    simp [leftSize]
    have hy : 1 ≤ logSize Y + max 0 (-a) + √H := by
      linarith [ly Y, le_max_left 0 (-a), Real.sqrt_nonneg H]
    apply le_trans _ (sh Y b _ hy (by unfold b; linarith))
    linarith [P.nonneg (b + ell Y), Q.nonneg (b + ell Y)]
  · intro z hz
    have zr := (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (ly z.im))).trans hz
    refine (measure_mono (far_subset_wall _ zr)).trans_lt
      ((hP z.im _ _ le_rfl (by positivity)).trans_lt ?_)
    rw [zero_add, ENNReal.ofReal_lt_one, div_lt_one (by positivity)]
    calc
      _ ≤ z.re / 4 := by
        linarith [raw z.im, Q.nonneg (ell z.im)]
      _ < 1 + z.re / 4 := by linarith
      _ ≤ _ := le_self_pow₀ (by linarith) (by decide)

lemma chart (h : Blue μ d) : μ (Chart.region (1/2)) < ∞ := by
  obtain ⟨_,_,h⟩ := h.budget.bounds
  have he : translated 0 (1/2) = Chart.region (1/2) := by
    unfold translated; simp only [zero_add]; rfl
  rw [← he]
  exact (h.chart _ _ (by positivity)).trans_lt ENNReal.ofReal_lt_top

end Blue
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
