module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcProbe
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini for probes

Generic estimates on a product space hold also at iterated generic
probes (budget is product). Conversely for estimates of some forms,
with measurability assumptions (`join`, etc.). In particular estimates
for averages then follow by probing the fibers. Think σ-finite measures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe

set_option autoImplicit false

public section
noncomputable section

open MeasureTheory Filter

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : ℋ (Measure α)} {ν : ℋ (Measure β)}

section Prod
variable [∀ [Cur], SFinite μ] [∀ [Cur], SFinite ν]

/-- Split a product probe into iterated probes. -/
theorem split {P : LProbe (α × β) → Prop}
    (h : ∀ᶠ z in lProbe (μ.prod ν), P z) :
    ∀ᶠ z in lProbe μ, ∀ᶠ w in lProbe ν, P ⟨(z.x, w.x), z.b * w.b⟩ := by
  -- Use the marginal density at the first probe, then apply the budget
  -- inequality to the original density in the fiber.
  obtain ⟨u, p, ⟨C, hu⟩, h⟩ := eventually_lProbe.mp h
  refine eventually_lProbe.mpr ⟨fun x => ∫ y, u (x, y) ∂ν,
    fun x => Integrable (fun y => u (x, y)) ν ∧ ∀ᵐ y ∂ν, p (x, y), ⟨C, ?_⟩, ?_⟩
  · evt [hu]
    obtain ⟨h0, hi, hc, hp⟩ := hu
    rw [integral_prod _ hi] at hc
    exact ⟨fun _ => integral_nonneg fun _ => h0 _, hi.integral_prod_left, hc,
      hi.prod_right_ae.and (Measure.ae_ae_of_ae_prod hp)⟩
  · intro z hz
    have hp := ae (p := fun y => p (z.x, y)) (hz.mono fun h => h.1.2)
    have hb := le_budget (u := fun y => u (z.x, y)) (r := z.b) (μ := ν)
      ((hu.and hz).mono fun ⟨h, g⟩ => ⟨fun _ => h.1 _, g.1.1, g.2⟩)
    exact (hp.and hb).mono fun _ ⟨a, b⟩ => h _ (a.and b)

variable {G : Gauge} {r : ℋ ℝ}

/-- Product L¹ estimate from iterated estimates. -/
theorem join_one [NormedAddCommGroup E] {f : ℋ (α × β → E)}
    (hm : Ev (AEStronglyMeasurable f (μ.prod ν)))
    (h : ∀ᶠ z in lProbe μ, G.OneProbe ν (fun y => f (z.x, y)) (r * z.b ^ 2)) :
    G.OneProbe (μ.prod ν) f r := by
  have hi : G.OneProbe μ (fun x => ∫ y, ‖f (x, y)‖ ∂ν) r := h.mono fun z hz =>
    Gauge.OneProbe.integral (Eventually.mono hz fun _ hw => hw.norm)
  have hs : Ev (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) := by
    apply of_ae
    have hs : ∀ᶠ z in lProbe μ, Ev (AEStronglyMeasurable (fun y => f (z.x, y)) ν) :=
      ae (hm.mono fun h => h.prodMk_left)
    exact (h.and hs).mono fun _ ⟨h, hs⟩ => h.integrable hs
  have ha := hi.integrable (hm.mono fun h => h.norm.integral_prod_right')
  have hf : Ev (Integrable (fun x => ‖f x‖) (μ.prod ν)) := by
    evt [hm, hs, ha]
    exact ((integrable_prod_iff hm).mpr ⟨hs, ha⟩).norm
  exact .of_integral hf (hi.integral.congr (hf.mono fun h => (integral_prod _ h).symm))

theorem join_two [NormedAddCommGroup E] {f : ℋ (α × β → E)}
    (hm : Ev (AEStronglyMeasurable f (μ.prod ν)))
    (h : ∀ᶠ z in lProbe μ, G.LTwo ν (fun y => f (z.x, y)) (r * z.b)) :
    G.LTwo (μ.prod ν) f r := by
  refine Gauge.lTwo_iff_sq.mpr (join_one (hm.mono fun h => h.norm.pow 2) ?_)
  exact h.mono fun _ hz => Eventually.mono (Gauge.lTwo_iff_sq.mp hz) fun _ hw =>
    hw.congr_right (Ev.all (by intro; simp only [mul_pow]))

/-- Join estimates with a weight depending on both points. -/
theorem join [SeminormedAddCommGroup E] {f : ℋ (α × β → E)}
    {g : ℋ (α × β → ℝ)}
    (hm : Ev (AEStronglyMeasurable (fun x => ‖f x‖) (μ.prod ν)))
    (hg : Ev (AEStronglyMeasurable g (μ.prod ν)))
    (h : ∀ᶠ z in lProbe μ, ∀ᶠ w in lProbe ν,
      G.Dom (f (z.x, w.x)) (g (z.x, w.x) * (z.b * w.b))) :
    ∀ᶠ p in lProbe (μ.prod ν), G.Dom (f p.x) (g p.x * p.b) := by
  -- Test against scalar multipliers which absorb the weight.
  have aux (m : ℋ (α × β → ℝ)) (c : ℋ ℝ)
      (hm' : Ev (AEStronglyMeasurable m (μ.prod ν)))
      (hc : Ev (∀ x, |m x * g x| ≤ |c|)) :
      G.LTwo (μ.prod ν) (fun x => m x * ‖f x‖) c := by
    refine join_two ((hm'.and hm).mono fun ⟨h, g⟩ => h.mul g) ?_
    refine h.mono fun z hz => hz.mono fun w hw =>
      (hw.norm.mul_left _).mono ?_
    evt [hc]
    rw [← mul_assoc, mul_assoc c, abs_mul, abs_mul c]
    exact mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)
  have hi : Ev (AEStronglyMeasurable (fun x => (g x)⁻¹) (μ.prod ν)) :=
    hg.mono fun h => h.aemeasurable.inv.aestronglyMeasurable
  -- Use 1/g (for an unweighted estimate) and 1 - g*(1/g)
  -- (to catch the case of zero weight; RHS bound zero there).
  have h₁ := aux (fun x => (g x)⁻¹) 1 hi (by
    apply Ev.all
    intro i x
    by_cases e : g x = 0 <;> simp [e])
  have h₂ := aux (fun x => 1 - g x * (g x)⁻¹) 0
    ((hg.and hi).mono fun ⟨a, b⟩ => aestronglyMeasurable_const.sub (a.mul b)) (by
      apply Ev.all
      intro i x
      by_cases e : g x = 0 <;> simp [e])
  filter_upwards [h₁, h₂] with p h₁ h₂
  have d₁ : G.Dom (g p.x * (g p.x)⁻¹ * ‖f p.x‖) (g p.x * p.b) := by
    simp only [one_mul] at h₁
    simp only [mul_assoc]
    exact h₁.mul_left _
  apply Gauge.Dom.of_norm
  apply ((h₂.mono (b := g p.x * p.b) (Ev.all (by
    intro
    rw [zero_mul, abs_zero]
    exact abs_nonneg _))).add d₁).congr
  apply Ev.all
  intro
  simp only [sub_mul, one_mul, sub_add_cancel]

end Prod

/-- An a.e.-measurable map with pushforward domination by a fixed factor
respects probes (keeping the budget). -/
theorem tendsto_map₀ {f : ℋ (α → β)} {c : ENNReal} (hc : c ≠ ⊤)
    (h : Ev (AEMeasurable f μ ∧ μ.map f ≤ c • ν)) :
    Tendsto (fun z => (⟨f z.x, z.b⟩ : LProbe β)) (lProbe μ) (lProbe ν) := by
  intro _ hp
  obtain ⟨u, p, ⟨C, hu⟩, hp⟩ := eventually_lProbe.mp hp
  refine eventually_lProbe.mpr
    ⟨fun x => u (f x), fun x => p (f x), ⟨c.toReal * C, ?_⟩,
      fun z hz => hp ⟨f z.x, z.b⟩ hz⟩
  evt [hu, h]
  obtain ⟨hu, hi, hb, hp⟩ := hu
  have hs := hi.smul_measure hc
  have hi := hs.mono_measure h.2
  have hx : ∀ᵐ x ∂μ, p (f x) :=
    ae_of_ae_map h.1 (ae_mono h.2 (Measure.ae_smul_measure hp c))
  refine ⟨fun _ => hu _, hi.comp_aemeasurable h.1, ?_, hx⟩
  rw [← integral_map h.1 hi.aestronglyMeasurable]
  refine (integral_mono_measure h.2 (Eventually.of_forall hu) hs).trans ?_
  rw [integral_smul_measure]
  exact mul_le_mul_of_nonneg_left hb ENNReal.toReal_nonneg

theorem tendsto_map {f : ℋ (α → β)} {c : ENNReal} (hc : c ≠ ⊤)
    (h : Ev (Measurable f ∧ μ.map f ≤ c • ν)) :
    Tendsto (fun z => (⟨f z.x, z.b⟩ : LProbe β)) (lProbe μ) (lProbe ν) :=
  tendsto_map₀ hc (h.mono fun h => ⟨h.1.aemeasurable, h.2⟩)

theorem tendsto_mp {f : ℋ (α → β)} (h : Ev (MeasurePreserving f μ ν)) :
    Tendsto (fun z => (⟨f z.x, z.b⟩ : LProbe β)) (lProbe μ) (lProbe ν) := by
  apply tendsto_map ENNReal.one_ne_top
  evt [h]
  rw [one_smul, h.map_eq]
  exact ⟨h.measurable, le_rfl⟩

theorem split_right [∀ [Cur], SFinite μ] [∀ [Cur], SFinite ν]
    {P : LProbe (α × β) → Prop} (h : ∀ᶠ z in lProbe (μ.prod ν), P z) :
    ∀ᶠ w in lProbe ν, ∀ᶠ z in lProbe μ, P ⟨(z.x, w.x), w.b * z.b⟩ :=
  split ((tendsto_mp (Ev.all Measure.measurePreserving_swap)).eventually h)

theorem one_le (μ : Measure α) [IsFiniteMeasure μ] :
    ∀ᶠ z in lProbe μ, Ev (1 ≤ z.b) := by
  refine eventually_lProbe.mpr ⟨fun _ => 1, fun _ => True, ⟨μ.real Set.univ, ?_⟩, ?_⟩
  · exact Ev.all ⟨fun _ => zero_le_one, integrable_const _,
      by simp, Eventually.of_forall fun _ => trivial⟩
  · exact fun _ h => h.mono fun h => (le_of_eq Real.sqrt_one.symm).trans h.2

variable {G : Gauge}

/-- Minkowski-style estimate: integrate out fixed finite parameter space.
(As with `OneProbe.integral`, only claims a bound on the formal integral.) -/
theorem mean [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} [IsFiniteMeasure μ] [∀ [Cur], SFinite ν]
    {f : ℋ (α → β → E)} {w : ℋ (β → ℝ)}
    (hm : Ev (AEStronglyMeasurable (Function.uncurry f) (μ.prod ν)))
    (hw : Ev (AEStronglyMeasurable w ν))
    (h : ∀ᶠ z in lProbe μ, ∀ᶠ p in lProbe ν,
      G.Dom (f z.x p.x) (w p.x * p.b)) :
    ∀ᶠ p in lProbe ν, G.Dom (∫ t, f t p.x ∂μ) (w p.x * p.b) := by
  -- Switch order via product probe. The parameter budget can be
  -- added to the estimate since bounded below by 1.
  have hj : ∀ᶠ z in lProbe (μ.prod ν),
      G.Dom (f z.x.1 z.x.2) (w z.x.2 * z.b) := by
    refine join (f := Function.uncurry f) (g := w ∘ Prod.snd)
      (hm.mono fun h => h.norm)
      (hw.mono fun h => h.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd) ?_
    filter_upwards [h, one_le μ] with z hz hb
    refine hz.mono fun p hp => hp.mono ?_
    evt [hb]
    change |w p.x * p.b| ≤ |w p.x * (z.b * p.b)|
    rw [mul_left_comm _ z.b, abs_mul z.b]
    exact le_mul_of_one_le_left (abs_nonneg _) (hb.trans (le_abs_self _))
  -- Now add that budget once more to pass from L² to L¹.
  refine (split_right hj).mono fun p hp => Gauge.OneProbe.integral ?_
  filter_upwards [hp, one_le μ] with z hz hb
  apply hz.mono
  evt [hb]
  rw [← mul_assoc, abs_mul _ z.b, abs_mul _ (z.b ^ 2), abs_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (hb.trans (le_abs_self _)) (by decide))
    (abs_nonneg _)

theorem pos (μ : ℋ (Measure α)) [∀ [Cur], SigmaFinite μ] :
    ∀ᶠ z in lProbe μ, Ev (0 < z.b) := by
  have h : Ev (∃ u : α → ℝ, (∀ x, 0 ≤ u x) ∧ Integrable u μ ∧ (∫ x, u x ∂μ) ≤ 1 ∧
      ∀ᵐ x ∂μ, 0 < u x) := by
    apply Ev.all
    intro
    obtain ⟨u, h, hm, hi⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
    have hg : Integrable (fun x => (u x : ℝ)) μ := by
      refine ⟨hm.coe_nnreal_real.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => NNReal.coe_nonneg _)).mpr ?_⟩
      simpa only [ENNReal.ofReal_coe_nnreal] using hi.trans_le le_top
    rw [lintegral_coe_eq_integral _ hg, ENNReal.ofReal_lt_one] at hi
    exact ⟨_, fun _ => NNReal.coe_nonneg _, hg, hi.le, Eventually.of_forall h⟩
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp h
  exact eventually_lProbe.mpr ⟨_, _, ⟨1, hu⟩,
    fun _ hz => hz.mono fun hz => lt_of_lt_of_le (Real.sqrt_pos_of_pos hz.1) hz.2⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe
