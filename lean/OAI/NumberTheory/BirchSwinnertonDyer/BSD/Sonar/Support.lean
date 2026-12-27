module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Roll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Dense

/-!
# Support recurrence and crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {x y : ℝ → ℝ} {z : Ω → ℝ}

/-- All sufficiently late oscillations can be made small (not necessarily zero). -/
def Quiet (x : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ᶠ u in 𝓝 t, |x u - x t| ≤ ε

/-- Both tails occur on intervals. -/
def Both (x : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, (∃ t, ∀ᶠ u in 𝓝 t, x u < a) ∧ (∃ t, ∀ᶠ u in 𝓝 t, a < x u)

private lemma visit (h : ReadsAt ⊤ x z) {ψ : ℝ → ℝ} (hc : Continuous ψ)
    {t : ℝ} (ht : ∀ᶠ u in 𝓝 t, 0 < ψ (x u)) :
    0 < μ {ω | 0 < ψ (z ω)} ∧ ∀ A : ℝ, ∃ u, A ≤ u ∧ 0 < ψ (x u) := by
  let φ (v : ℝ) := min (max (ψ v) 0) 1
  have hn (v) : 0 ≤ φ v := le_min (le_max_right ..) zero_le_one
  have he (v) : φ v ≠ 0 ↔ 0 < ψ v := by
    rw [← (hn v).lt_iff_ne']
    simp [φ]
  have k : Probe φ :=
    ⟨by unfold φ; fun_prop,
     1, 0, fun v => by simpa only [abs_of_nonneg (hn v), pow_zero, one_mul] using min_le_right _ _⟩
  obtain ⟨i,f,hf,hx,hz⟩ := h.window k
  have en (ω) : 0 ≤ f ω := by
    refine denseRange_phase.induction_on ω (isClosed_le continuous_const hf) (fun a => ?_)
    rw [hx]
    exact integral_nonneg (fun _ => hn _)
  let a := t - 1/2
  have p : 0 < f (phase a) := by
    rw [hx, integral_pos_iff_support_of_nonneg (fun u => hn (x u)) (i a),
      tile, Measure.restrict_apply' measurableSet_Ioc]
    exact volume.measure_pos_of_mem_nhds (inter_mem
      (ht.mono (fun _ hu => (he _).mpr hu))
      (Ioc_mem_nhds (by dsimp [a]; linarith) (by dsimp [a]; linarith)))
  have q : 0 < ∫ ω, f ω ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hf (integrable_phase hf) en p.ne'
  constructor
  · rw [hz, integral_pos_iff_support_of_nonneg (fun ω => hn (z ω)) (h.integrable k)] at q
    exact q.trans_le (measure_mono (fun ω hω => (he _).mp hω))
  intro A
  by_contra! r
  have e (v) (hv : A ≤ v) : f (phase v) = 0 := by
    rw [hx]
    apply integral_eq_zero_of_ae
    filter_upwards [tile_mem v] with u hu
    exact not_ne_iff.mp (fun g => ((he _).mp g).not_ge (r u (hv.trans hu.1.le)))
  obtain ⟨L,hL,l⟩ := ((eventually_ge_atTop 0).and (phase_law hf q)).exists
  specialize l A
  rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero] at l
  · linarith [(abs_lt.mp l).1]
  rw [Set.uIcc_of_le (by linarith)]
  exact fun v hv => e v hv.1

lemma ReadsAt.full (h : ReadsAt ⊤ x z) (hb : Both x) (hq : Quiet x) : Full z := by
  intro a b hab
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hq ((b-a)/3) (by linarith))
  obtain ⟨t,ht⟩ := (hb a).1
  obtain ⟨u,hu,hu'⟩ := (visit h (continuous_const.sub continuous_id')
    (ht.mono (fun _ e => sub_pos.mpr e))).2 A
  obtain ⟨t,ht⟩ := (hb b).2
  obtain ⟨v,hv,hv'⟩ := (visit h (continuous_id'.sub continuous_const)
    (ht.mono (fun _ e => sub_pos.mpr e))).2 A
  simp only [Pi.sub_apply] at hu' hv'
  let U := interior {t | x t < b}
  let V := interior {t | a < x t}
  have left (t) (ht : A ≤ t) (e : x t ≤ (a+b)/2) : t ∈ U :=
    mem_interior_iff_mem_nhds.mpr ((hA t ht).mono (fun w hw => show x w < b from by
      linarith [(abs_le.mp hw).2]))
  have right (t) (ht : A ≤ t) (e : (a+b)/2 ≤ x t) : t ∈ V :=
    mem_interior_iff_mem_nhds.mpr ((hA t ht).mono (fun w hw => show a < x w from by
      linarith [(abs_le.mp hw).1]))
  obtain ⟨w,-,wU,wV⟩ := isPreconnected_Ici (a := A) U V isOpen_interior isOpen_interior
    (fun t ht => (le_total _ _).imp (left t ht) (right t ht))
    ⟨u, hu, left u hu (by linarith)⟩
    ⟨v, hv, right v hv (by linarith)⟩
  have visit_w : ∀ᶠ t in 𝓝 w, 0 < min (x t - a) (b - x t) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp wU, mem_interior_iff_mem_nhds.mp wV]
      with t hu hv using lt_min (sub_pos.mpr hv) (sub_pos.mpr hu)
  simpa [sub_pos] using (visit h (ψ := fun s => min (s-a) (b-s)) (by fun_prop) visit_w).1

lemma Quiet.shift (h : Quiet x) (a : ℝ) : Quiet (fun t => x (t+a)) := by
  intro ε hε
  filter_upwards [(tendsto_atTop_add_const_right _ a tendsto_id).eventually (h ε hε)]
    with t ht
  exact (continuousAt_id.add_const a).eventually ht

lemma Quiet.sub (h : Quiet x) (k : Quiet y) : Quiet (fun t => x t - y t) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with t ht kt
  filter_upwards [ht,kt] with u hu ku
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

lemma quiet_of_continuousAt (h : ∀ᶠ t in atTop, ContinuousAt x t) : Quiet x := by
  intro ε hε
  filter_upwards [h] with t ht
  simpa [Metric.mem_closedBall, Real.dist_eq] using
    ht.eventually (Metric.closedBall_mem_nhds (x t) hε)

lemma Both.neg (h : Both x) : Both (fun t => -x t) := by
  intro a
  simpa [neg_lt, lt_neg] using (h (-a)).symm

private lemma spike (hx : Tendsto x (𝓝[>] 0) atTop) (ho : ∀ t, x (-t) = -x t)
    {C : ℝ} (hy : ∀ᶠ t in 𝓝 0, |y t| ≤ C) :
    Both (fun t => y t - x t) := by
  intro a
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), y t - x t < a ∧ a < y (-t) - x (-t) := by
    have g : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        (continuous_neg.tendsto 0))
    filter_upwards [hy.filter_mono nhdsWithin_le_nhds, g.eventually hy,
      hx.eventually (eventually_gt_atTop (C + |a|))] with t ht ht' hc
    rw [ho]
    constructor
    · linarith [(abs_le.mp ht).2, neg_le_abs a]
    · linarith [(abs_le.mp ht').1, le_abs_self a]
  obtain ⟨b,hb,r⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp e
  obtain ⟨t,ht,tb⟩ := exists_between (show 0 < b from hb)
  refine ⟨⟨t, ?_⟩, -t, ?_⟩
  · filter_upwards [Ioo_mem_nhds ht tb] with u hu using (r hu).1
  · filter_upwards [Ioo_mem_nhds (neg_lt_neg tb) (neg_lt_neg ht)] with u hu
    simpa using (r (show -u ∈ Set.Ioo 0 b from ⟨by linarith [hu.2], by linarith [hu.1]⟩)).2

lemma ReadsAt.full_of_spike (h : ReadsAt ⊤ x z) (hq : Quiet x)
    (hx : Tendsto x (𝓝[>] 0) atTop) (ho : ∀ t, x (-t) = -x t)
    (hb : ∀ a : ℝ, 0 < a → ∃ C, ∀ᶠ t in 𝓝 a, |x t| ≤ C) :
    Full z ∧ ∀ a : ℝ, 0 < a → Full (increment z a) := by
  constructor
  · exact h.full (by simpa using (spike hx ho (y := fun _ => 0) (C := 0) (by simp)).neg) hq
  · intro a ha
    obtain ⟨C,hC⟩ := hb a ha
    exact ((h.shift (b := a) tendsto_top).sub h).full
      (spike hx ho (C := C) ((show Tendsto (· + a) (𝓝 0) (𝓝 a) by
        simpa using (show Continuous (· + a) by fun_prop).tendsto (0:ℝ)).eventually hC))
      ((hq.shift _).sub hq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
