module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Event
public import OAI.NumberTheory.BSD.RADCOM.C04.Age.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Order.UpperLower

/-!
# Measure of jet events
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set MeasureTheory Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Independent axes, uniform on `(0, a i]`. -/
abbrev axes (a : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi fun i => Age.uniform (a i)

/-- Measure on the thickness coordinate times axes. -/
abbrev fiber (h : ℝ) (a : ι → ℝ) : Measure (ℝ × (ι → ℝ)) :=
  (volume.restrict (Ioc 0 h)).prod (axes a)

lemma axes_eq (a : ι → ℝ) :
    axes a = (∏ i, ENNReal.ofReal (a i)⁻¹) •
      volume.restrict (univ.pi fun i => Ioc 0 (a i)) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

lemma axes_ac (a : ι → ℝ) : axes a ≪ volume := by
  rw [axes_eq]
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

lemma fiber_ac (h : ℝ) (a : ι → ℝ) : fiber h a ≪ volume :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod (axes_ac _)

lemma nullMeasurable_axes {s : Set (ι → ℝ)} (hs : IsLowerSet s) (a : ι → ℝ) :
    NullMeasurableSet s (axes a) :=
  hs.ordConnected.nullMeasurableSet.mono_ac (axes_ac a)

lemma nullMeasurable_volume {U : Event ι} (hU : IsLowerSet U) :
    NullMeasurableSet U volume := by
  let e := MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)
  let g := e.symm ∘ (Prod.swap : (ℝ × (ι → ℝ)) → _)
  have he : MeasurePreserving e.symm volume volume :=
    ⟨e.symm.measurable, Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
  have hg : MeasurePreserving g volume volume := he.comp Measure.measurePreserving_swap
  let V := (Prod.swap ∘ e) ⁻¹' U
  have hV : IsLowerSet V := fun _ _ h => hU ⟨h none, fun i => h (some i)⟩

  rw [show U = g ⁻¹' V by ext; simp [g, V]]
  exact hV.ordConnected.nullMeasurableSet.preimage hg.quasiMeasurePreserving

lemma nullMeasurable_fiber {U : Event ι} (hU : IsLowerSet U) (h : ℝ) (a : ι → ℝ) :
    NullMeasurableSet U (fiber h a) :=
  (nullMeasurable_volume hU).mono_ac (fiber_ac h a)

omit [Fintype ι] in
lemma lower_fiber {U : Event ι} (hU : IsLowerSet U) (u : ℝ) :
    IsLowerSet (Prod.mk u ⁻¹' U) :=
  fun _ _ h => hU ⟨le_rfl, h⟩

lemma fiber_real_eq {U : Event ι} (hU : IsLowerSet U) {h : ℝ} (hh : 0 ≤ h) (a : ι → ℝ) :
    (fiber h a).real U = ∫ u in (0:ℝ)..h, (axes a).real (Prod.mk u ⁻¹' U) := by
  classical
  have hm := nullMeasurable_fiber hU h a
  rw [show (fiber h a).real U = ∫ z, U.indicator (fun _ => (1:ℝ)) z ∂fiber h a from by
    rw [integral_indicator₀ hm]; simp]
  rw [intervalIntegral.integral_of_le hh,
    integral_prod _ ((integrable_const _).indicator₀ hm)]
  congr 1
  ext u
  change (∫ y, (Prod.mk u ⁻¹' U).indicator (fun _ => (1:ℝ)) y ∂axes a) = _
  rw [integral_indicator₀ (nullMeasurable_axes (lower_fiber hU u) a)]
  simp

lemma axes_univ {a : ι → ℝ} (ha : ∀ i, 0 < a i) : axes a univ = 1 := by
  rw [Measure.pi_univ]
  simp [Age.uniform_univ (ha _)]

lemma fiber_univ (h : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i) :
    fiber h a univ = ENNReal.ofReal h := by
  rw [← univ_prod_univ, Measure.prod_prod, axes_univ ha,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, mul_one]

lemma ae_axis_ne (a : ι → ℝ) (i : ι) (t : ℝ) : ∀ᵐ y ∂axes a, y i ≠ t :=
  (axes_ac a).ae_le (Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i t)

lemma ae_indoor (a : ι → ℝ) : ∀ᵐ y ∂axes a, indoor a y := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [Measure.tendsto_eval_ae_ae (i := i) |>.eventually (Age.ae_mem_uniform (a i)),
    ae_axis_ne a i (a i)] with y hy ne
  exact ⟨hy.1, lt_of_le_of_ne hy.2 ne⟩

lemma ae_fiber (h : ℝ) (a : ι → ℝ) : ∀ᵐ z ∂fiber h a, z.1 ∈ Ioc 0 h ∧ indoor a z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_indoor a))

lemma uniform_real_Iic {d a : ℝ} (ha : 0 < a) (hd : d ∈ Icc 0 a) :
    (Age.uniform a).real (Iic d) = d / a := by
  rw [Measure.real, Age.uniform, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic,
    min_eq_right hd.2, Real.volume_Ioc, sub_zero, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr ha.le), ENNReal.toReal_ofReal hd.1,
    div_eq_inv_mul]

/-- Refresh one axis independently. -/
lemma axes_refresh [DecidableEq ι] {a : ι → ℝ} {i : ι} (ha : 0 < a i) :
    MeasurePreserving (fun z => Function.update z.1 i z.2)
      ((axes a).prod (Age.uniform (a i))) (axes a) := by
  refine ⟨measurable_update', (Measure.pi_eq ?_).symm⟩
  intro s hs
  have E : (fun z => Function.update z.1 i z.2) ⁻¹' univ.pi s =
      (univ.pi (Function.update s i univ)) ×ˢ (s i) := by
    ext ⟨y, v⟩
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [hj] using h j
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · subst j; simpa
      · simpa [hj] using h j
  rw [Measure.map_apply measurable_update' (.pi (to_countable _) (fun j _ => hs j)),
    E, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
    Age.uniform_univ ha, mul_one]
  refine Eq.trans ?_ (Finset.prod_erase_mul _ _ (Finset.mem_univ i))
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma fiber_refresh [DecidableEq ι] {a : ι → ℝ} {i : ι} (ha : 0 < a i) (h : ℝ) :
    MeasurePreserving (fun z => (z.1.1, Function.update z.1.2 i z.2))
      ((fiber h a).prod (Age.uniform (a i))) (fiber h a) :=
  ((MeasurePreserving.id _).prod (axes_refresh ha)).comp (measurePreserving_prodAssoc ..)

lemma fiber_axisTest {a : ι → ℝ} {i : ι} (ha : 0 < a i) {d : ℝ} (hd : d ∈ Icc 0 (a i))
    {U : Event ι} (hU : IsLowerSet U) (hI : ReadsOnly U {i}ᶜ) (h : ℝ) :
    (fiber h a).real (U ∩ axisTest i d) = (fiber h a).real U * (d / a i) := by
  classical
  have E : (fun z => (z.1.1, Function.update z.1.2 i z.2)) ⁻¹' (U ∩ axisTest i d) =
      U ×ˢ (Iic d) := by
    ext ⟨⟨u, y⟩, v⟩
    simp only [mem_preimage, mem_inter_iff, mem_prod, mem_axisTest, mem_Iic,
      Function.update_self]
    exact and_congr_left' (hI.iff fun j hj => Function.update_of_ne hj ..)
  rw [← uniform_real_Iic ha hd, Measure.real,
    ← (fiber_refresh ha h).measure_preimage (nullMeasurable_fiber
      (hU.inter (lower_axisTest i d)) h a), E, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

lemma ae_affine_ne (h : ℝ) (a : ι → ℝ) {c : ℝ} {b : ι → ℝ}
    (ne : c ≠ 0 ∨ b ≠ 0) (t : ℝ) :
    ∀ᵐ z ∂fiber h a, c * z.1 + ∑ i, b i * z.2 i ≠ t := by
  classical
  let l : (ℝ × (ι → ℝ)) →ₗ[ℝ] ℝ := {
    toFun := fun z => c * z.1 + ∑ i, b i * z.2 i
    map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]; ring
    map_smul' := by
      intro r z
      simp [mul_left_comm _ r, mul_add, Finset.mul_sum]
  }
  let s : AffineSubspace ℝ (ℝ × (ι → ℝ)) := {
    carrier := {z | l z = t}
    smul_vsub_vadd_mem' := by
      simp only [mem_ofPred_eq, vsub_eq_sub, vadd_eq_add]
      intro r x y z hx hy hz
      rw [map_add, hz, map_smul, map_sub, hx, hy, sub_self, smul_zero, zero_add]
  }
  rw [ae_iff]
  simp only [not_not, ne_eq]
  have : (volume : Measure (ℝ × (ι → ℝ))).IsAddHaarMeasure := by
    change (Measure.prod volume (Measure.pi fun _ => volume)).IsAddHaarMeasure
    infer_instance
  refine fiber_ac h a (Measure.addHaar_affineSubspace volume s ?_)
  intro hs
  have hl (z) : l z = t := show z ∈ s from by simp [hs]
  have h0 : t = 0 := (hl 0).symm.trans (map_zero l)
  rcases ne with hc | hb
  · exact hc (by simpa [l, h0] using hl (1, 0))
  · apply hb
    ext i
    simpa [l, h0] using hl (0, fun j => if j = i then 1 else 0)

lemma measurable_levelTest (b : ι → ℝ) (t : ℝ) : MeasurableSet (levelTest b t) :=
  measurableSet_lt (by fun_prop) measurable_const

lemma fiber_levelTest_sub_le (h : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (b : ι → ℝ) {s t : ℝ} (hst : s ≤ t) :
    (fiber h a).real (levelTest b t) - (fiber h a).real (levelTest b s) ≤ t - s := by
  suffices H : fiber h a (levelTest b t \ levelTest b s) ≤ ENNReal.ofReal (t-s) by
    rw [← measureReal_sdiff (monotone_levelTest b hst) (measurable_levelTest b s)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq
      (ENNReal.toReal_ofReal (sub_nonneg.mpr hst))
  rw [Measure.prod_apply_symm ((measurable_levelTest _ _).diff (measurable_levelTest _ _))]
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (t - s) ∂(axes a) := by
      refine lintegral_mono fun y => ?_
      have e : (fun u => (u, y)) ⁻¹' (levelTest b t \ levelTest b s) =
          Ico (s - ∑ i, b i * y i) (t - ∑ i, b i * y i) := by
        ext u; simp [mem_levelTest, lt_sub_iff_add_lt, and_comm]
      rw [e]
      exact (Measure.restrict_le_self _).trans_eq (by rw [Real.volume_Ico]; ring_nf)
    _ = _ := by rw [lintegral_const, axes_univ ha, mul_one]

lemma lipschitz_fiber_levelTest (h : ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (b : ι → ℝ) :
    LipschitzWith 1 (fun t => (fiber h a).real (levelTest b t)) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro t s
  rw [NNReal.coe_one, one_mul]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s t (le_of_not_ge hst)
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst),
    abs_of_nonneg (sub_nonneg.mpr (measureReal_mono (monotone_levelTest b hst)))]
  exact fiber_levelTest_sub_le h ha b hst

lemma law_snd (B : Box) (a : ι → ℝ) (U : Event ι) :
    (Age.law B a).real (Prod.snd ⁻¹' U) = B.ell * (fiber B.h a).real U := by
  rw [show Prod.snd ⁻¹' U = (univ : Set ℝ) ×ˢ U by ext; simp]
  rw [Measure.real, Age.law, Measure.prod_prod, Measure.restrict_apply_univ, Band.oc,
    Real.volume_Ioc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr B.lo_lt_hi.le)]
  rfl

lemma law_ae_snd (B : Box) (a : ι → ℝ) :
    Tendsto Prod.snd (ae (Age.law B a)) (ae (fiber B.h a)) := by
  unfold Age.law Band.oc fiber axes
  exact Measure.quasiMeasurePreserving_snd.tendsto_ae

lemma law_simplex (B : Box) (a : ι → ℝ) (t : ℝ) (b : ι → ℝ) :
    (Age.law B a).real (Age.simplex t b) = B.ell * (fiber B.h a).real (levelTest b t) :=
  law_snd B a (levelTest b t)

lemma law_simplex_sub_le (B : Box) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (b : ι → ℝ) {s t : ℝ} (hst : s ≤ t) :
    (Age.law B a).real (Age.simplex t b) - (Age.law B a).real (Age.simplex s b) ≤
      B.ell * (t - s) := by
  rw [law_simplex, law_simplex, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (fiber_levelTest_sub_le _ ha b hst) B.ell_pos.le

lemma continuous_law_simplex (B : Box) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (b : ι → ℝ) : Continuous (fun t => (Age.law B a).real (Age.simplex t b)) := by
  simp only [law_simplex]
  exact continuous_const.mul (lipschitz_fiber_levelTest _ ha b).continuous

lemma law_ae_affine_ne (B : Box) (a : ι → ℝ) {c : ℝ} {b : ι → ℝ}
    (ne : c ≠ 0 ∨ b ≠ 0) (t : ℝ) :
    ∀ᵐ r ∂Age.law B a, c * r.u + ∑ i, b i * r.y i ≠ t :=
  (law_ae_snd B a).eventually (ae_affine_ne _ a ne t)

end OAI.NumberTheory.BSD.RADCOM.Jet
