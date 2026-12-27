module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Sun
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Differentiating at nonzero times
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal

def g (μ : Measure ℝ) (x : ℝ) : ℝ :=
  (μ.rnDeriv volume x).toReal

def window (x r : ℝ) := Icc (x-r) (x+r)

/-- Regular nonzero point. -/
structure Spot (μ : Measure ℝ) (x : ℝ) : Prop where
  ne : x ≠ 0
  finite : ∀ᶠ r in 𝓝[>] (0:ℝ), μ (window x r) < ∞
  lim : Tendsto (fun r => μ.real (window x r) / (2*r)) (𝓝[>] 0) (𝓝 (g μ x))

variable {μ : Measure ℝ}

abbrev Patches := {p : ℚ × ℚ // (0:ℝ) ∉ Icc (p.1:ℝ) p.2}

def patch (p : Patches) : Set ℝ := Icc p.val.1 p.val.2

lemma patch_nhds {x : ℝ} (hx : x ≠ 0) : ∃ p, patch p ∈ 𝓝 x := by
  rcases hx.lt_or_gt with h|h
  · obtain ⟨a,ha⟩ := exists_rat_lt x
    obtain ⟨b,hb,hb0⟩ := exists_rat_btwn h
    exact ⟨⟨(a,b),fun e => hb0.not_ge e.2⟩, Icc_mem_nhds ha hb⟩
  · obtain ⟨a,ha0,ha⟩ := exists_rat_btwn h
    obtain ⟨b,hb⟩ := exists_rat_gt x
    exact ⟨⟨(a,b),fun e => ha0.not_ge e.1⟩, Icc_mem_nhds ha hb⟩

lemma Local.sf (h : Local μ) : SigmaFinite μ := by
  refine Measure.sigmaFinite_of_countable ((countable_range patch).insert {0}) ?_ ?_
  · rintro _ (rfl|⟨p,rfl⟩)
    · exact h.zero
    · exact h.finite isCompact_Icc p.prop
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x = 0
    · exact ⟨_,Or.inl rfl,hx⟩
    · obtain ⟨p,hp⟩ := patch_nhds hx
      exact ⟨_, Or.inr ⟨p,rfl⟩, mem_of_mem_nhds hp⟩

lemma Local.spot (h : Local μ) : ∀ᵐ x ∂volume, Spot μ x := by
  have := h.sf
  have step (p : Patches) : ∀ᵐ x ∂volume, patch p ∈ 𝓝 x → Spot μ x := by
    let s := patch p
    have fin : μ s < ∞ := h.finite isCompact_Icc p.prop
    have := isFiniteMeasure_restrict.mpr fin.ne
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (μ.restrict s) volume,
      μ.rnDeriv_lt_top volume, μ.rnDeriv_restrict volume (s := s) measurableSet_Icc] with x lim lt e hx
    have hx' : x ∈ s := mem_of_mem_nhds hx
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
    have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Metric.closedBall x t ⊆ s := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)] with t ht
      exact (Metric.closedBall_subset_closedBall ht).trans sub
    rw [e, indicator_of_mem hx'] at lim
    refine ⟨fun e => p.prop (e ▸ hx'), hs.mono ?_,
      ((ENNReal.tendsto_toReal lt.ne).comp lim).congr' ?_⟩
    · intro t ht
      rw [window, ← Real.closedBall_eq_Icc]
      exact (measure_mono ht).trans_lt fin
    · filter_upwards [hs,self_mem_nhdsWithin] with t ht (pos : 0 < t)
      rw [Function.comp_apply, Measure.restrict_eq_self _ ht, Real.volume_closedBall,
        ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), Real.closedBall_eq_Icc]; rfl
  filter_upwards [ae_all_iff.mpr step, show ∀ᵐ x ∂volume, x ≠ (0:ℝ) by simp [ae_iff]] with x hstep hx
  obtain ⟨p,hp⟩ := patch_nhds hx
  exact hstep p hp

lemma g_nonneg (μ x) : 0 ≤ g μ x := ENNReal.toReal_nonneg

lemma measurable_g (μ) : Measurable (g μ) := (μ.measurable_rnDeriv _).ennreal_toReal

variable {x : ℝ}

lemma scaled_rad {a : ℝ} (ha : 0 < a) : Tendsto (a * ·) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi (0:ℝ)) (a := 0) (tendsto_id.const_mul a)), Eventually.mono self_mem_nhdsWithin fun _ => mul_pos ha⟩

lemma Spot.scaled (h : Spot μ x) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun r => μ.real (window x (a*r)) / (2*r)) (𝓝[>] 0) (𝓝 (a * g μ x)) := by
  refine ((h.lim.comp (scaled_rad ha)).const_mul a).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Function.comp_apply]
  field_simp

lemma avoid_zero (hx : x ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ∉ window x r := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (abs_pos.mpr hx))] with r hr e
  exact hr.not_ge (abs_le.mpr ⟨by linarith [e.2], by linarith [e.1]⟩)

variable {M : Bool → Measure ℝ} {i j : Bool} {y : ℝ}

lemma Compose.central (h : Compose M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : Spot (M i) x) (hy : Spot (M j) y) (hz : Spot (M (i ^^ j)) (x+y)) :
    min (a * g (M i) x) (Real.exp x * (b * g (M j) y)) ≤
      (a+b) * g (M (i ^^ j)) (x+y) := by
  have hab := add_pos ha hb
  have te : Tendsto (fun r => Real.exp (x-a*r)) (𝓝[>] 0) (𝓝 (Real.exp x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun r => Real.exp (x-a*r)) by fun_prop).tendsto 0
  refine le_of_tendsto_of_tendsto ((hx.scaled ha).min (te.mul (hy.scaled hb))) (hz.scaled hab) ?_
  filter_upwards [self_mem_nhdsWithin, (scaled_rad ha).eventually hx.finite,
    (scaled_rad hb).eventually hy.finite, (scaled_rad hab).eventually hz.finite,
    (scaled_rad ha).eventually (avoid_zero hx.ne),
    (scaled_rad hb).eventually (avoid_zero hy.ne),
    (scaled_rad hab).eventually (avoid_zero hz.ne),
    (scaled_rad (add_pos ha hab)).eventually (avoid_zero hy.ne)]
    with r (hr : 0 < r) fx fy fz nx ny nz nd
  have e := h i j _ _ _ _
    (by linarith [mul_pos ha hr]) (by linarith [mul_pos hb hr]) nx ny
  rw [show x-a*r+(y-b*r) = x+y-(a+b)*r by ring,
    show x+a*r+(y+b*r) = x+y+(a+b)*r by ring] at e
  have dis : Disjoint (window x (a*r)) (window (x+y) ((a+b)*r)) :=
    disjoint_left.mpr fun _ tx tz => nd ⟨by linarith [tx.2,tz.1], by linarith [tx.1,tz.2]⟩
  have ht := ENNReal.toReal_mono fz.ne (e nz dis)
  change (min ((M i) (window x _)) (_ * (M j) (window y _))).toReal ≤ _ at ht
  rw [ENNReal.toReal_min fx.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fy.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at ht
  rw [← mul_div_assoc, min_div_div_right (by positivity)]
  exact div_le_div_of_nonneg_right ht (by positivity)

lemma Compose.double (h : Compose M)
    (hx : Spot (M i) x) (hy : Spot (M false) (2*x)) :
    g (M i) x ≤ (1 + Real.exp (-x)) * g (M false) (2*x) := by
  have z : Spot (M (i ^^ i)) (x+x) := by simpa [two_mul] using hy
  simpa [← mul_assoc, ← Real.exp_add, two_mul] using h.central one_pos (Real.exp_pos (-x)) hx hx z

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
