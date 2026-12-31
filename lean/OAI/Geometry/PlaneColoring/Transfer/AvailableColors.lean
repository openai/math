module

public import OAI.Geometry.PlaneColoring.CircleMaps

/-!
Weak colourings and the key two-step lemma on available colours.
See `available_from_support`.
-/

@[expose] public section

noncomputable section
open _root_.MeasureTheory Filter _root_.Topology Set

namespace OAI.Geometry.PlaneColoring.Transfer

open EuclideanFiveColor (spatialSupport)

/-- The unit direction with radian angle `t`. -/
abbrev step (t : ℝ) : ℂ := EuclideanFiveColor.direction t

@[fun_prop] lemma continuous_step : Continuous step :=
  EuclideanFiveColor.direction_continuous.comp (AddCircle.continuous_mk' _)

lemma norm_step (t : ℝ) : ‖step t‖ = 1 := EuclideanFiveColor.direction_norm _

lemma step_arg {z : ℂ} (hz : ‖z‖ = 1) : step z.arg = z := by
  simpa [step, hz] using Complex.norm_mul_exp_arg_mul_I z

lemma step_add_pi (t : ℝ) : step (t + Real.pi) = -step t := by
  simpa only [step, AddCircle.coe_add] using EuclideanFiveColor.direction_add_pi t

private lemma two_step :
    Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => step p.1 + step p.2)
      (volume.prod volume) volume := by
  simpa only [Function.comp_def, EuclideanFiveColor.angleChart, EuclideanFiveColor.angularSum,
    zero_add, Complex.ofReal_one, one_mul] using!
    angularSum_chart_quasiMeasurePreserving 0 one_ne_zero

/-- A weak colouring: endpoints distinct almost surely, when directions are
given by an (unnormalized) Lebesgue angle. -/
def Weak (c : ℂ → Fin 6) : Prop :=
  ∀ᵐ p : ℂ × ℝ ∂volume.prod volume, c p.1 ≠ c (p.1 + step p.2)

/-- Translation is continuous in measure (for an L¹ function). -/
private theorem translation_in_measure {f : ℂ → ℤ} (hf : MemLp f 1 volume)
    {a : ℕ → ℂ} {x : ℂ} (ha : Tendsto a atTop (𝓝 x)) :
    TendstoInMeasure volume (fun n y => f (a n + y)) atTop (fun y => f (x + y)) := by
  let g : C(ℂ, C(ℂ, ℂ)) := ContinuousMap.curry ⟨_, continuous_fst.add continuous_snd⟩
  have hg (x) : MeasurePreserving (g x) volume volume := measurePreserving_add_left _ x
  let F := hf.toLp f
  let H (x) := Lp.compMeasurePreserving _ (hg x) F
  have hH : Continuous H :=
    Continuous.compMeasurePreservingLp continuous_const g.continuous hg ENNReal.one_ne_top
  have he (x) : H x =ᵐ[volume] (fun y => f (x + y)) :=
    (Lp.coeFn_compMeasurePreserving F (hg x)).trans
      ((hg x).quasiMeasurePreserving.ae hf.coeFn_toLp)
  exact TendstoInMeasure.congr (fun n => he (a n)) (he x)
    (tendstoInMeasure_of_tendsto_Lp ((hH.tendsto x).comp ha))

/-- For convergent centres, extract a subsequence on which colours after two unit
steps stabilize almost surely. -/
lemma stabilize {c : ℂ → Fin 6} (hc : Measurable c)
    {a : ℕ → ℂ} {x : ℂ} (ha : Tendsto a atTop (𝓝 x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ t : ℝ ∂volume, ∀ᵐ u : ℝ ∂volume,
      ∀ᶠ n in atTop, c (a (σ n) + step t + step u) = c (x + step t + step u) := by
  let s := Metric.closedBall x 3
  let f := s.indicator (fun y => ((c y).val : ℤ))
  have hf : MemLp f 1 volume := by
    apply (memLp_indicator_iff_restrict measurableSet_closedBall).mpr
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x 3)) := ⟨by
      simpa using (isCompact_closedBall x 3).measure_lt_top (μ := volume)⟩
    refine MemLp.of_bound ((measurable_of_countable (fun i : Fin 6 => (i.val : ℤ))).comp hc).aestronglyMeasurable 6 ?_
    exact .of_forall fun y => by
      simp
  obtain ⟨σ, hσ, h⟩ := (translation_in_measure hf ha).exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_⟩
  apply Measure.ae_ae_of_ae_prod (p := fun p : ℝ × ℝ =>
    ∀ᶠ n in atTop, c (a (σ n) + step p.1 + step p.2) = c (x + step p.1 + step p.2))
  filter_upwards [two_step.ae h] with ⟨t, u⟩ hp
  let y := step t + step u
  have hy : dist (x+y) x < 3 := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (norm_add_le _ _).trans_lt (by rw [norm_step, norm_step]; norm_num)
  have hy' : ∀ᶠ n in atTop, dist (a (σ n)+y) x < 3 :=
    ((ha.comp hσ.tendsto_atTop).add_const y).eventually
      ((isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds hy)
  have eq : ∀ᶠ n in atTop, f (a (σ n)+y) = f (x+y) := by
    exact hp.eventually (show ∀ᶠ z in 𝓝 _, z = f (x+y) from by rw [nhds_discrete]; exact Eq.refl _)
  filter_upwards [eq, hy'] with n hn hy'
  unfold f at hn
  rw [indicator_of_mem (Metric.mem_closedBall.mpr hy'.le),
      indicator_of_mem (Metric.mem_closedBall.mpr hy.le)] at hn
  rw [add_assoc, add_assoc]
  exact Fin.ext (Int.ofNat_inj.mp hn)

abbrev edgeMeasure : Measure (ℂ × ℝ) := volume.prod volume

lemma edge_flip : MeasurePreserving
    (fun p : ℂ × ℝ => (p.1 + step p.2, p.2 + Real.pi)) edgeMeasure edgeMeasure := by
  have h := (measurePreserving_add_right volume Real.pi).skew_product
    (g := fun t z => z + step t)
    (measurable_snd.add (continuous_step.measurable.comp measurable_fst))
    (.of_forall fun t => (measurePreserving_add_right volume (step t)).map_eq)
  exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)

lemma edge_end : Measure.QuasiMeasurePreserving
    (fun p : ℂ × ℝ => p.1 + step p.2) edgeMeasure volume :=
  Measure.quasiMeasurePreserving_fst.comp edge_flip.quasiMeasurePreserving

variable {c : ℂ → Fin 6} {i : Fin 6}

/-- Safe to recolour to i without increasing supports. -/
def Available (c : ℂ → Fin 6) (i : Fin 6) (x : ℂ) : Prop :=
  x ∈ spatialSupport c i ∧ ∀ᵐ t ∂volume, i ≠ c (x + step t)

def Alternative (c : ℂ → Fin 6) (i : Fin 6) (x : ℂ) : Prop :=
  ∃ j, i ≠ j ∧ Available c j x

lemma available_self_ae (hc : Measurable c) (hw : Weak c) :
    ∀ᵐ x ∂volume, Available c (c x) x := by
  unfold Weak at hw
  exact (ae_mem_spatialSupport hc).and (Measure.ae_ae_of_ae_prod hw)

/-- If x is in colour i's support, then almost everywhere on its unit
circle some other colour is available. Indeed this is immediate for
typical x of colour i; approximate by such x and use stabilization
after two steps to pass availability to the limit. -/
lemma available_from_support (hc : Measurable c) (hw : Weak c)
    {x : ℂ} (hx : x ∈ spatialSupport c i) :
    ∀ᵐ t ∂volume, Alternative c i (x + step t) := by
  have hclose : spatialSupport c i ⊆ closure {y | ∀ᵐ t ∂volume, Alternative c i (y + step t)} := by
    apply spatialSupport_subset_of_ae_mem hc isClosed_closure
    have h : ∀ᵐ p ∂edgeMeasure, Alternative c (c p.1) (p.1 + step p.2) := by
      filter_upwards [edge_end.ae (available_self_ae hc hw), hw] with p ha hw
      exact ⟨_, hw, ha⟩
    filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
    rintro rfl
    exact subset_closure hy
  obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.mp (hclose hx)
  change ∀ n, ∀ᵐ t ∂volume, Alternative c i (a n + step t) at ha
  obtain ⟨σ, hσ, h⟩ := stabilize hc hax
  filter_upwards [ae_all_iff.mpr ha, h] with t ht h
  choose j hj using fun n => ht (σ n)
  have hfreq : ∃ k, ∃ᶠ n in atTop, j n = k :=
    frequently_exists.mp (Eventually.of_forall (fun n => ⟨_, rfl⟩)).frequently
  obtain ⟨k, hk⟩ := hfreq
  refine ⟨k, ?_, ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := hk.exists
    exact (hj n).1
  · refine (isClosed_spatialSupport c k).mem_of_frequently_of_tendsto ?_
      ((hax.comp hσ.tendsto_atTop).add_const (step t))
    exact hk.mono (by rintro n rfl; exact (hj n).2.1)
  · filter_upwards [ae_all_iff.mpr (fun n => (hj n).2.2), h] with u hu hu'
    obtain ⟨n, rfl, hn⟩ := (hk.and_eventually hu').exists
    rw [← hn]
    exact hu n

section Measurable

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

lemma measurableSet_ae {μ : Measure B} [SFinite μ] {p : A → B → Prop}
    (hp : MeasurableSet {q : A × B | p q.1 q.2}) :
    MeasurableSet {a | ∀ᵐ b ∂μ, p a b} :=
  measurableSet_eq_fun
    (measurable_measure_prodMk_left (ν := μ) hp.compl)
    measurable_const

variable {C : A → ℂ → Fin 6} {x : A → ℂ}

lemma measurableSet_available (hC : Measurable (Function.uncurry C)) (hx : Measurable x)
    (i : Fin 6) : MeasurableSet {a | Available (C a) i (x a)} :=
  (measurableSet_spatialSupport hC hx i).inter (measurableSet_ae
    ((measurableSet_eq_fun measurable_const (hC.comp (measurable_fst.prodMk
      ((hx.comp measurable_fst).add (continuous_step.measurable.comp measurable_snd))))).compl))

lemma measurableSet_alternative (hc : Measurable c) (i : Fin 6) :
    MeasurableSet {x | Alternative c i x} := by
  simp only [Alternative, ofPred_exists]
  exact MeasurableSet.iUnion fun _ => (measurableSet_setOfPred.mpr measurable_const).inter
    (measurableSet_available (C := fun _ => c) (hc.comp measurable_snd) measurable_id _)

end Measurable

lemma alternative_if_hits (hc : Measurable c) (hw : Weak c) (i : Fin 6) :
    ∀ᵐ x ∂volume, ∀ t, x + step t ∈ interior (spatialSupport c i) → Alternative c i x := by
  have h : ∀ᵐ p ∂edgeMeasure, p.1 ∈ spatialSupport c i → Alternative c i (p.1 + step p.2) := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact .of_forall fun x =>
        eventually_imp_distrib_left.mpr (available_from_support hc hw)
    · exact ((isClosed_spatialSupport c i).measurableSet.preimage measurable_fst).imp
        ((measurableSet_alternative hc i).preimage edge_end.measurable)
  filter_upwards [Measure.ae_ae_of_ae_prod (edge_flip.quasiMeasurePreserving.ae h)] with x hx
  simp only [step_add_pi, ← sub_eq_add_neg, add_sub_cancel_right] at hx
  intro t ht
  by_contra! hn
  have hm : IsOpen {u | x + step u ∈ interior (spatialSupport c i)} :=
    isOpen_interior.preimage (continuous_const.add continuous_step)
  apply (hm.measure_pos volume ⟨t, ht⟩).ne'
  have hae : ∀ᵐ u ∂volume, x + step u ∉ interior (spatialSupport c i) :=
    hx.mono fun u hu hum => hn (hu (interior_subset hum))
  simpa only [not_not] using ae_iff.mp hae

end OAI.Geometry.PlaneColoring.Transfer
