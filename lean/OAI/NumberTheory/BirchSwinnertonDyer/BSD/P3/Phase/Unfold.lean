module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Rep

/-!
# Unfolding phase integrals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BSD.P3
open P2 WeilGroup

variable {p : Nat.Primes}

namespace Phase

def strip (p : Nat.Primes) (a : ℝ) : Set TimeAxis :=
  TimeType.t ⁻¹' Ico a (a + period p)

lemma measurableSet_strip (a) : MeasurableSet (strip p a) :=
  TimeType.continuous_t.measurable measurableSet_Ico

def scaled (p : Nat.Primes) : Measure (Phase p) :=
  ENNReal.ofReal (period p) • volume

instance : IsFiniteMeasure (scaled p) := by
  constructor; simp [scaled]

lemma strip_lift (a) :
    MeasurePreserving (TimeType.homeo.symm : ℝ × GQ → TimeAxis)
      ((volume.restrict (Ico a (a + period p))).prod (TimeType.haarProb GQ))
      (volume.restrict (strip p a)) := by
  have e : TimeType.homeo.symm ⁻¹' strip p a = Ico a (a + period p) ×ˢ univ := by
    ext x
    simp [strip]; rfl
  rw [Measure.restrict_prod_eq_prod_univ, ← e]
  exact TimeType.measurePreserving_homeo_symm.restrict_preimage (measurableSet_strip _)

lemma scaled_eq : scaled p = Measure.map (of p) (volume.restrict (strip p 0)) := by
  rw [scaled, ← measurePreserving_chart.map_eq, uniform, Measure.prod_smul_left,
    Measure.map_smul _ measurable_chart.aemeasurable,
    smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (period_pos p)).ne'
      ENNReal.ofReal_ne_top, one_smul, ← (strip_lift _).map_eq,
    Measure.map_map measurable_of TimeType.homeo.symm.measurable]
  rfl

lemma deck_strip (x : TimeAxis) (a) :
    volume {w : WeilGroup p | x * deck w ∈ strip p a} = 1 := by
  obtain ⟨n, hn, hu⟩ := existsUnique_add_zsmul_mem_Ico (period_pos p) x.t a
  convert volume_deg (p := p) n using 2
  ext w; simp only [_root_.Set.mem_ofPred_eq, strip, mem_preimage, TimeType.mul_t, deck_t]
  exact ⟨fun h => hu _ (by simpa using h), fun h => by simpa [h] using hn⟩

lemma deck_strip_inv (x : TimeAxis) (a) :
    volume {w : WeilGroup p | x / deck w ∈ strip p a} = 1 := by
  obtain ⟨n, hn, hu⟩ := existsUnique_add_zsmul_mem_Ico (period_pos p) x.t a
  convert volume_deg (p := p) (-n) using 2
  ext w; simp only [_root_.Set.mem_ofPred_eq, strip, mem_preimage, TimeType.div_t, deck_t]
  exact ⟨fun h => neg_eq_iff_eq_neg.mp (hu _ (by simpa [sub_eq_add_neg] using h)),
    fun h => by simpa [h] using hn⟩

lemma strip_unfold {f : TimeAxis → ℝ≥0∞} (hf : Measurable f) (p : Nat.Primes) (a) :
    ∫⁻ x in strip p a, ∫⁻ w : WeilGroup p, f (x * deck w) = ∫⁻ x, f x := by
  classical
  let g (w : WeilGroup p) (x : TimeAxis) := if x / deck w ∈ strip p a then f x else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite ((measurable_snd.div (deck.continuous.measurable.comp measurable_fst))
      (measurableSet_strip _)) (hf.comp measurable_snd) measurable_const
  rw [lintegral_lintegral_swap]
  · have h (w : WeilGroup p) : ∫⁻ x in strip p a, f (x * deck w) = ∫⁻ x, g w x := by
      rw [← lintegral_mul_right_eq_self (g w) (deck w), ← lintegral_indicator (measurableSet_strip _)]
      exact lintegral_congr fun x => by simp [g, indicator]
    simp_rw [h]
    rw [lintegral_lintegral_swap hg.aemeasurable]
    refine lintegral_congr fun x => ?_
    let s := {w : WeilGroup p | x / deck w ∈ strip p a}
    have hs : MeasurableSet s :=
      (measurable_const.div deck.continuous.measurable) (measurableSet_strip _)
    have e (w) : g w x = s.indicator (fun _ => f x) w := by simp [g, indicator, s]
    simp_rw [e]
    rw [lintegral_indicator hs, setLIntegral_const, deck_strip_inv, mul_one]
  · exact (hf.comp (measurable_fst.mul (deck.continuous.measurable.comp measurable_snd))).aemeasurable

def unfold (x : Phase p × WeilGroup p) : TimeAxis := x.1.rep * deck x.2

@[fun_prop] lemma measurable_unfold : Measurable (unfold (p := p)) :=
  (measurable_rep.comp measurable_fst).mul (deck.continuous.measurable.comp measurable_snd)

lemma lintegral_unfold (p : Nat.Primes) {f : TimeAxis → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, ∫⁻ w : WeilGroup p, f (q.rep * deck w) ∂volume ∂scaled p = ∫⁻ x, f x := by
  rw [scaled_eq, lintegral_map _ measurable_of]
  · rw [← strip_unfold hf p 0]
    refine lintegral_congr fun x => ?_
    obtain ⟨g,h⟩ := of_eq.mp (of_rep (of p x)).symm
    conv => rhs; rw [← lintegral_mul_left_eq_self _ g]
    simp_rw [h, map_mul, mul_assoc]
  · exact (hf.comp measurable_unfold).lintegral_prod_right'

lemma measurePreserving_unfold (p : Nat.Primes) :
    MeasurePreserving unfold ((scaled p).prod volume) volume := by
  refine ⟨measurable_unfold, (Measure.ext_iff_lintegral _).mpr fun f hf => ?_⟩
  rw [lintegral_map hf measurable_unfold, lintegral_prod]
  · exact lintegral_unfold p hf
  · exact (hf.comp measurable_unfold).aemeasurable

lemma measurePreserving_of (a : ℝ) :
    MeasurePreserving (of p) (volume.restrict (strip p a)) (scaled p) := by
  refine ⟨measurable_of, (Measure.ext_iff_lintegral _).mpr fun f hf => ?_⟩
  rw [lintegral_map hf measurable_of, ← lintegral_indicator (measurableSet_strip _)]
  refine (lintegral_unfold p ((hf.comp measurable_of).indicator (measurableSet_strip a))).symm.trans ?_
  refine lintegral_congr fun q => ?_
  let s := {w : WeilGroup p | q.rep * deck w ∈ strip p a}
  have hs : MeasurableSet s :=
    (measurable_const.mul deck.continuous.measurable) (measurableSet_strip _)
  classical
  have e (w) : (strip p a).indicator (f ∘ of p) (q.rep * deck w) =
      s.indicator (fun _ => f q) w := by simp [s, indicator]
  simp_rw [e]
  rw [lintegral_indicator hs, setLIntegral_const, deck_strip, mul_one]

lemma volume_eq :
    (volume : Measure (Phase p)) = (ENNReal.ofReal (period p))⁻¹ • scaled p := by
  rw [scaled, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (period_pos p)).ne'
    ENNReal.ofReal_ne_top, one_smul]

lemma integral_unfold (p : Nat.Primes) {f : TimeAxis → ℝ} (hf : Integrable f) :
    ∫ q, ∫ w : WeilGroup p, f (q.rep * deck w) ∂volume ∂scaled p = ∫ x, f x := by
  conv => rhs; rw [← (measurePreserving_unfold p).map_eq]
  rw [integral_map measurable_unfold.aemeasurable, integral_prod]
  · rfl
  · exact (measurePreserving_unfold p).integrable_comp_of_integrable hf
  · rw [(measurePreserving_unfold p).map_eq]; exact hf.1

lemma integral_fold (p : Nat.Primes) {f : TimeAxis → ℝ} (hf : Integrable f) :
    ∫ q : Phase p, fold f q = ∫ x, f x := by
  unfold fold
  rw [integral_const_mul, ← integral_unfold p hf, scaled, integral_smul_measure,
    ENNReal.toReal_ofReal (period_pos p).le, smul_eq_mul]

lemma integrable_fold (p : Nat.Primes) {f : TimeAxis → ℝ} (hf : Integrable f) :
    Integrable (fold f : Phase p → ℝ) := by
  rw [volume_eq]
  exact ((((measurePreserving_unfold p).integrable_comp_of_integrable hf).integral_prod_left
    ).const_mul (period p)).smul_measure
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (period_pos p)).ne')

lemma integral_foldAt {f : TimeAxis → ℝ} (hf : Integrable f) (r : Phase p) :
    ∫ q, foldAt f r q = ∫ x, f x := by
  obtain ⟨y,rfl⟩ := of_surjective r
  simp_rw [foldAt_of]
  rw [integral_fold, integral_div_right_eq_self]
  exact (measurePreserving_div_right volume y).integrable_comp_of_integrable hf

lemma integrable_foldAt {f : TimeAxis → ℝ} (hf : Integrable f) (r : Phase p) :
    Integrable (foldAt f r) := by
  obtain ⟨y,rfl⟩ := of_surjective r
  rw [funext (foldAt_of f y)]
  exact integrable_fold _ ((measurePreserving_div_right volume y).integrable_comp_of_integrable hf)

lemma measurePreserving_smul (p : Nat.Primes) (x : TimeAxis) :
    MeasurePreserving (fun q : Phase p => x • q) volume volume := by
  have hs : Measurable (fun q : Phase p => x • q) := by fun_prop
  refine ⟨hs, ?_⟩
  have e : (x * ·) ⁻¹' strip p x.t = strip p 0 := by
    ext; simp [strip]
  have h := (measurePreserving_of (p := p) x.t).comp
    ((measurePreserving_mul_left volume x).restrict_preimage (measurableSet_strip x.t))
  rw [e] at h
  rw [volume_eq, Measure.map_smul _ hs.aemeasurable]
  congr 1
  conv => lhs; rw [← (measurePreserving_of 0).map_eq, Measure.map_map hs measurable_of]
  exact h.map_eq

lemma quasiMeasurePreserving_of : Measure.QuasiMeasurePreserving (of p) volume volume := by
  refine ⟨measurable_of, ?_⟩
  rw [← (measurePreserving_unfold p).map_eq, Measure.map_map measurable_of measurable_unfold,
    show of p ∘ unfold = Prod.fst from funext fun x => by simp [unfold]]
  apply Measure.quasiMeasurePreserving_fst.absolutelyContinuous.trans
  exact fun s hs => by simp [scaled, hs]

instance : Measure.IsOpenPosMeasure (volume : Measure (Phase p)) where
  open_pos _ hU hne hn :=
    ((hU.preimage continuous_of).measure_pos volume (of_surjective.nonempty_preimage.mpr hne)).ne'
      (quasiMeasurePreserving_of.preimage_null hn)

lemma measurePreserving_chart' (a) :
    MeasurePreserving (chart p) ((uniform p a).prod (TimeType.haarProb GQ)) volume := by
  refine ⟨measurable_chart, ?_⟩
  rw [uniform, Measure.prod_smul_left,
    Measure.map_smul _ measurable_chart.aemeasurable, volume_eq]
  congr 1
  exact ((measurePreserving_of a).comp (strip_lift a)).map_eq

end Phase
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
