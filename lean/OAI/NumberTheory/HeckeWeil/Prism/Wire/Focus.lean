module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Equation
public import OAI.NumberTheory.HeckeWeil.Prism.KernelAPI

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T Filter Topology Real MeasureTheory
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

/-- Hub-normalized signal. -/
def focal : PL Site := (Pair.mk (hub (-1)) (-v.δ)).pl

/-- Active halfspace. -/
def cut : Set Site := {z | 0 < v.focal z}

lemma focal_apply (z : Site) : v.focal z = -z.ofLp.1 - v.δ := by
  simp [focal, WithLp.prod_inner_apply, hub, sub_eq_add_neg]

lemma measurableSet_cut : MeasurableSet v.cut :=
  measurableSet_lt measurable_const v.focal.continuous.measurable

variable [KernelAPI]

lemma focal_ne : ∀ᵐ z ∂bose 0, v.focal z ≠ 0 := by
  rw [ae_iff]
  simp only [not_not, ne_eq]
  apply withDensity_absolutelyContinuous
  rw [KernelAPI.volume_site, Measure.map_apply (by fun_prop)
      (measurableSet_eq_fun v.focal.continuous.measurable measurable_const)]
  refine measure_mono_null (t := {-v.δ} ×ˢ Set.univ) ?_ (by simp)
  intro x hx
  simp only [Set.mem_preimage, Set.mem_ofPred, v.focal_apply] at hx
  exact ⟨Set.mem_singleton_iff.mpr (by linarith), trivial⟩

variable [Finite R] [Nonempty R]

lemma focal_hinge :
    ∫ z, (v.focal z)⁺ ∂bose 0 = log ((1 - rexp (-v.δ))⁻¹) := by
  change ∫ z, (⟪hub (-1), z⟫ - v.δ)⁺ ∂bose 0 = _
  have nrm : ‖hub (-1)‖ = 1 := by simp [hub]
  rw [KernelAPI.bose_hinge _ (.inl v.δ_pos), nrm, div_one, one_mul,
      KernelAPI.partition_full v.δ_pos]

lemma hinge_late (f : PL Site) :
    ∀ᶠ J in atTop, Integrable (fun z => (J * v.focal z + f z)⁺) (bose 0) := by
  filter_upwards [eventually_gt_atTop (f 0 / v.δ)] with J h
  let g := J • v.focal + f
  have hg : g 0 < 0 := by
    simp [g, v.focal_apply]; linarith [(div_lt_iff₀ v.δ_pos).mp h]
  apply KernelAPI.bose_PL0 (f := g ⊔ 0)
  filter_upwards [g.continuous.continuousAt.eventually (gt_mem_nhds hg)]
    with z (hz : g z < 0) using max_eq_right hz.le

lemma majorant (f : PL Site) :
    ∃ J, 0 ≤ J ∧ Integrable (fun z => (J * v.focal z + |f z|)⁺) (bose 0) := by
  obtain ⟨J, h, k⟩ := ((eventually_ge_atTop 0).and (v.hinge_late (f ⊔ -f))).exists
  exact ⟨J, h, k⟩

lemma integrableOn_cut (f : PL Site) :
    IntegrableOn f v.cut (bose 0) := by
  obtain ⟨J, h, k⟩ := v.majorant f
  refine k.restrict.mono' f.continuous.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem v.measurableSet_cut] with z (hz : 0 < v.focal z)
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (mul_nonneg h hz.le)).trans (le_max_left _ _)

lemma focus_limit (f : PL Site) :
    Tendsto (fun J => (∫ z, (J * v.focal z + f z)⁺ ∂bose 0) -
      J * log ((1 - rexp (-v.δ))⁻¹)) atTop (𝓝 (∫ z in v.cut, f z ∂bose 0)) := by
  let F J z := (J * v.focal z + f z)⁺ - (J * v.focal z)⁺
  obtain ⟨k, hk, m⟩ := v.majorant f
  rw [← integral_indicator v.measurableSet_cut]
  refine Tendsto.congr' (f₁ := fun J => ∫ z, F J z ∂bose 0) ?_
    (tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ m ?_)
  · filter_upwards [v.hinge_late f, v.hinge_late 0, eventually_ge_atTop 0] with J h g hj
    simp only [PL.zero_apply, add_zero] at g
    rw [integral_sub h g, ← v.focal_hinge, ← integral_const_mul]
    simp [posPart, mul_max_of_nonneg _ _ hj]
  · refine Eventually.of_forall fun J => ?_
    exact Continuous.aestronglyMeasurable (by unfold F posPart; fun_prop)
  · filter_upwards [eventually_ge_atTop k] with J h
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs]
    unfold F
    generalize v.focal z = t
    generalize f z = a
    rcases le_total 0 t with p | n
    · refine le_trans ?_ ((le_add_of_nonneg_left (mul_nonneg hk p)).trans (le_max_left _ _))
      grind [posPart_def]
    · have := mul_le_mul_of_nonpos_right h n
      have := mul_nonpos_of_nonneg_of_nonpos hk n
      grind [posPart_def]
  · filter_upwards [v.focal_ne] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (-f z / v.focal z), eventually_ge_atTop 0] with J h hj
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · rw [Set.indicator_of_notMem (show z ∉ v.cut from not_lt.mpr hneg.le)]
      rw [div_le_iff_of_neg hneg] at h
      have := mul_nonpos_of_nonneg_of_nonpos hj hneg.le
      unfold F; rw [posPart_eq_zero.mpr this, posPart_eq_zero.mpr (by linarith), sub_self]
    · rw [Set.indicator_of_mem (show z ∈ v.cut from hpos)]
      rw [div_le_iff₀ hpos] at h
      have := mul_nonneg hj hpos.le
      unfold F; rw [posPart_eq_self.mpr this, posPart_eq_self.mpr (by linarith)]; ring

/-- Tap envelope plus offset. -/
def signal (x) c := v.chart x + PL.const c

lemma amount_limit (x) (c) :
    Tendsto (fun J => v.amount x J (v.t J + c) - J * v.Rlog) atTop
      (𝓝 (v.d * ∫ z in v.cut, v.signal x c z ∂bose 0)) := by
  refine ((v.focus_limit (v.signal x c)).const_mul _).congr fun J => ?_
  rw [amount, Rlog, mul_left_comm J v.d, mul_sub]
  congr 2
  refine integral_congr_ae (.of_forall fun z => congrArg posPart ?_)
  rw [focal_apply]
  simp [signal, base, t, WithLp.prod_inner_apply, hub]
  ring

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio
