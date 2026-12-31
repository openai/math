module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Change
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Singular measures

A max-integral representation for a convex function of a strike price.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open MeasureTheory Set Filter Topology

lemma rightD_translate (f : ℝ → ℝ) (x d : ℝ) :
    RightD (fun t => f (x + t)) d ↔ HasDerivWithinAt f d (Ioi x) x := by
  constructor
  · intro h
    simpa [Function.comp_def] using
      h.comp_of_eq x (((hasDerivWithinAt_id x (Ioi x)).sub_const x))
       (fun y hy => sub_pos.mpr (show x < y from hy)) (by simp)
  · intro h
    simpa [Function.comp_def, RightD] using
      h.comp_of_eq 0 (((hasDerivWithinAt_id 0 (Ioi (0 : ℝ))).const_add x))
       (fun y hy => lt_add_of_pos_right x hy) (by simp)

lemma fence {f g : ℝ → ℝ} {a b : ℝ}
    (cf : Continuous f) (cg : Continuous g) (ab : a ≤ b)
    (end_le : f b ≤ g b)
    (der : ∀ x ∈ Ioo a b, ∃ d e, RightD (fun t => f (x + t)) d ∧
      RightD (fun t => g (x + t)) e ∧ e ≤ d) : f a ≤ g a := by
  rcases ab.eq_or_lt with rfl|ab
  · exact end_le
  apply le_of_tendsto_of_tendsto (cf.continuousWithinAt (s := Ioi a))
    (cg.continuousWithinAt (s := Ioi a))
  filter_upwards [Ioo_mem_nhdsGT ab] with c hc
  let δ := g c - f c
  have d x (hx : x ∈ Ico c b) : ∃ e, HasDerivWithinAt (fun y => g y - f y)
      e (Ici x) x ∧ e ≤ 0 := by
    obtain ⟨p, q, hf, hg, le⟩ := der x ⟨hc.1.trans_le hx.1, hx.2⟩
    rw [rightD_translate] at hf hg
    exact ⟨_, (hg.sub hf).Ici_of_Ioi, sub_nonpos.mpr le⟩
  choose! e has nonpos using d
  have := image_le_of_deriv_right_le_deriv_boundary (B := fun _ => δ)
    (cg.sub cf).continuousOn has le_rfl continuousOn_const
    (B' := fun _ => 0) (fun _ _ => hasDerivWithinAt_const ..) nonpos
    (right_mem_Icc.mpr hc.2.le)
  exact sub_nonneg.mp ((sub_nonneg.mpr end_le).trans this)

variable {μ : Measure unitInterval} [IsFiniteMeasure μ]

lemma integrable {f : unitInterval → ℝ} (cf : Continuous f) : Integrable f μ :=
  cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_integral {f : ℝ → unitInterval → ℝ}
    (cf : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂μ) := by
  simpa using continuous_parametric_integral_of_continuous (μ := μ) cf isCompact_univ

lemma rightD_integral {f : ℝ → unitInterval → ℝ} {d : unitInterval → ℝ}
    (cf : ∀ t, Continuous (f t))
    (has : ∀ x, RightD (fun t => f t x) (d x)) (M : ℝ)
    (bd : ∀ t > 0, ∀ x, |f t x - f 0 x| ≤ t * M) :
    RightD (fun t => ∫ x, f t x ∂μ) (∫ x, d x ∂μ) := by
  refine rightD_iff.mpr ((tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ => M) (F := fun t x => t⁻¹ * (f t x - f 0 x)) ?_ ?_
    (integrable_const M) (Eventually.of_forall fun x => rightD_iff.mp (has x))).congr ?_)
  · exact Eventually.of_forall fun t =>
      (continuous_const.mul ((cf t).sub (cf 0))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
    exact bd _ ht _
  · intro t
    rw [integral_const_mul, integral_sub (integrable (cf t)) (integrable (cf 0))]

lemma rightD_cut (c : ℝ) {p F : ℝ → ℝ} {d}
    (cp : Continuous p) (mp : Monotone p)
    (has : RightD (fun t => F (p t)) d) :
    RightD (fun t => F (max (p t) c)) (if c ≤ p 0 then d else 0) := by
  split
  · next h =>
    refine has.congr (fun t ht => ?_) (by rw [max_eq_left h])
    rw [max_eq_left (h.trans (mp (mem_Ioi.mp ht).le))]
  · next h =>
    have lt := lt_of_not_ge h
    refine (hasDerivWithinAt_const _ _ (F c)).congr_of_eventuallyEq ?_
      (by rw [max_eq_right lt.le])
    filter_upwards [cp.continuousWithinAt (gt_mem_nhds lt)] with t (ht : p t < c)
    rw [max_eq_right ht.le]

lemma rightD_max_integral (a : unitInterval) :
    RightD (fun t => ∫ x : unitInterval, max ((a : ℝ) + t) (x : ℝ) ∂μ)
      (μ.real (Iic a)) := by
  rw [show μ.real (Iic a) = ∫ x, (Iic a).indicator (fun _ => (1 : ℝ)) x ∂μ by
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]]
  refine rightD_integral (by intro; fun_prop) ?_ 1 ?_
  · intro x
    have := rightD_cut (F := id) (p := fun t => (a : ℝ) + t) x
      (by fun_prop) (by intro s t le; dsimp; gcongr)
      ((hasDerivWithinAt_id ..).const_add _)
    rw [add_zero] at this
    rwa [indicator_apply]
  · intro t ht x
    exact (abs_max_sub_max_le_abs ..).trans_eq (by simp [abs_of_pos ht])

lemma ext_max_integral {ν : Measure unitInterval} [IsFiniteMeasure ν]
    (eq : ∀ a : ℝ, 0 ≤ a →
      ∫ x : unitInterval, max a (x : ℝ) ∂μ = ∫ x : unitInterval, max a (x : ℝ) ∂ν) : μ = ν := by
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν)]
  congr 1
  refine ((rightD_max_integral (μ := μ) a).derivWithin
    (uniqueDiffWithinAt_Ioi _)).symm.trans ?_
  refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi _)
  exact (rightD_max_integral (μ := ν) a).congr
    (fun t ht => eq _ (add_nonneg a.2.1 (mem_Ioi.mp ht).le))
    (eq _ (add_nonneg a.2.1 le_rfl))

private lemma cdf {f : ℝ → ℝ} (cv : ConvexOn ℝ univ f) (cf : Continuous f) :
    ∃ F : StieltjesFunction ℝ, ∀ x, HasDerivWithinAt f (F x) (Ioi x) x := by
  let d x := derivWithin f (Ioi x) x
  have has x : HasDerivWithinAt f (d x) (Ioi x) x :=
    cv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have mono : Monotone d := fun _ _ le => cv.monotoneOn_rightDeriv (by simp) (by simp) le
  refine ⟨⟨d, mono, ?_⟩, has⟩
  intro x
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro a ha; filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le (mono hy)
  · intro a ha
    have l := (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)).mp (has x)
    obtain ⟨y, hy, lt⟩ : ∃ y > x, slope f x y < a :=
      (Eventually.and (eventually_mem_nhdsWithin) (l.eventually (gt_mem_nhds ha))).exists
    have c : ContinuousAt (fun z => slope f z y) x := by
      simp only [slope_def_field]
      exact (continuousAt_const.sub cf.continuousAt).div
        (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hy.ne')
    filter_upwards [Ico_mem_nhdsGE hy, c.continuousWithinAt (gt_mem_nhds lt)] with z hz h
    exact (cv.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ _) hz.2).trans_lt h

private lemma cdf_map {F : StieltjesFunction ℝ} {m : ℝ}
    (lo : ∀ x, x < 0 → F x = 0) (hi : ∀ x, 1 ≤ x → F x = m) :
    ∃ ν : Measure unitInterval, IsFiniteMeasure ν ∧ ν.real univ = m ∧
      ∀ x : unitInterval, (x : ℝ) < 1 → ν.real (Iic x) = F x := by
  have bot : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot 0] using fun x hx => (lo x hx).symm
  have top : Tendsto F atTop (𝓝 m) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] using fun x hx => (hi x hx).symm
  have := F.isFiniteMeasure bot top
  let p : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have mp : Measurable p := continuous_projIcc.measurable
  have nn {x} (hx : 0 ≤ x) : 0 ≤ F x :=
    (lo (-1) (by norm_num)).symm.trans_le (F.mono ((by norm_num : (-1 : ℝ) ≤ 0).trans hx))
  refine ⟨F.measure.map p, by infer_instance, ?_, ?_⟩
  · rw [measureReal_def, Measure.map_apply mp MeasurableSet.univ, preimage_univ,
      F.measure_univ bot top, sub_zero, ENNReal.toReal_ofReal]
    exact (nn zero_le_one).trans_eq (hi 1 le_rfl)
  · intro x hx
    have pre : p ⁻¹' Iic x = Iic (x : ℝ) := by
      ext y
      change max 0 (min 1 y) ≤ (x : ℝ) ↔ y ≤ _
      simp [x.2.1, not_le.mpr hx]
    rw [measureReal_def, Measure.map_apply mp measurableSet_Iic, pre, F.measure_Iic bot,
      sub_zero, ENNReal.toReal_ofReal (nn x.2.1)]

theorem strike {f : ℝ → ℝ} (cv : ConvexOn ℝ univ f) (cf : Continuous f) {m : ℝ}
    (lo : ∀ x ≤ 0, f x = f 0) (hi : ∀ x, 1 ≤ x → f x = x * m) :
    ∃ ν : Measure unitInterval, IsFiniteMeasure ν ∧ ν.real univ = m ∧
      ∀ a, 0 ≤ a → f a = ∫ x : unitInterval, max a (x : ℝ) ∂ν := by
  obtain ⟨F, d⟩ := cdf cv cf
  have left x (hx : x < 0) : F x = 0 := by
    rw [← (d x).derivWithin (uniqueDiffWithinAt_Ioi _)]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi _)
    refine (hasDerivWithinAt_const _ _ (f 0)).congr_of_eventuallyEq ?_ (lo x hx.le)
    filter_upwards [Ioo_mem_nhdsGT hx] using fun y hy => lo y hy.2.le
  have right x (hx : 1 ≤ x) : F x = m := by
    rw [← (d x).derivWithin (uniqueDiffWithinAt_Ioi _)]
    refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffWithinAt_Ioi _)
    have : HasDerivWithinAt (fun t => t * m) m (Ioi x) x := by
      simpa using (hasDerivWithinAt_id x (Ioi x)).mul_const m
    exact this.congr (fun _ h => hi _ (hx.trans (mem_Ioi.mp h).le)) (hi x hx)
  obtain ⟨ν, fin, mass, map⟩ := cdf_map left right
  refine ⟨ν, fin, mass, ?_⟩
  intro a ha
  let g b := ∫ x : unitInterval, max b (x : ℝ) ∂ν
  have cg : Continuous g := continuous_integral (by unfold Function.uncurry; fun_prop)
  have endpt b (hb : 1 ≤ b) : f b = g b := by
    have e (x : unitInterval) : max b (x : ℝ) = b := max_eq_left (x.2.2.trans hb)
    simp only [hi b hb, g, e, integral_const, mass, smul_eq_mul, mul_comm]
  rcases le_total 1 a with h|h
  · exact endpt a h
  have df x := (rightD_translate ..).mpr (d x)
  have dg x (hx : x ∈ Ioo a 1) : RightD (fun t => g (x + t)) (F x) := by
    let y : unitInterval := ⟨x, ha.trans hx.1.le, hx.2.le⟩
    have := rightD_max_integral (μ := ν) y
    rwa [map _ hx.2] at this
  exact le_antisymm
    (fence cf cg h (endpt 1 le_rfl).le (fun x hx => ⟨_, _, df x, dg x hx, le_rfl⟩))
    (fence cg cf h (endpt 1 le_rfl).ge (fun x hx => ⟨_, _, dg x hx, df x, le_rfl⟩))

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
