module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole.Geom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Flux
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Metrizable


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
open Ad.RS Set Metric _root_.Filter Filter Topology

/-! ## Logarithms of flat norms -/

section Metric

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

structure Flat (H : Config X ι) (c : ι → ℝ) (K : ℝ) (u : X → ℝ) : Prop where
  harm : HarmOn u (punctured H)
  bound : ∀ x ∈ H.outside, |u x| ≤ K
  regular (i : ι) : ∃ v, HarmOn v (closedBall 0 1) ∧
    (∀ z, ‖z‖ ≤ 1 → |v z| ≤ K) ∧
    ∀ z, z ≠ 0 → ‖z‖ ≤ 1 → u ((H.hole i).map z) = c i * Real.log ‖z‖ + v z

def Pay (H : Config X ι) (c : ι → ℝ) (K : ℝ) : Prop := ∃ u, Flat H c K u

variable {H : Config X ι} {c c' : ι → ℝ} {K K' : ℝ}

namespace Pay

lemma zero (H : Config X ι) : Pay H 0 0 :=
  ⟨fun _ ↦ 0, harmOn_const, by simp, fun _ ↦ ⟨fun _ ↦ 0, harmOn_const, by simp, by simp⟩⟩

lemma mono (h : Pay H c K) (hle : K ≤ K') : Pay H c K' := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, hu.harm, fun _ h ↦ (hu.bound _ h).trans hle, ?_⟩
  intro i
  obtain ⟨v,hv,b,e⟩ := hu.regular i
  exact ⟨v,hv,fun _ h ↦ (b _ h).trans hle,e⟩

lemma add (h : Pay H c K) (h' : Pay H c' K') : Pay H (c+c') (K+K') := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨w,hw⟩ := h'
  refine ⟨u+w, hu.harm.add hw.harm, fun _ hx ↦
    (abs_add_le _ _).trans (add_le_add (hu.bound _ hx) (hw.bound _ hx)), ?_⟩
  intro i
  obtain ⟨v,hv,b,e⟩ := hu.regular i
  obtain ⟨v',hv',b',e'⟩ := hw.regular i
  refine ⟨v+v', hv.add hv', fun _ h ↦
    (abs_add_le _ _).trans (add_le_add (b _ h) (b' _ h)), ?_⟩
  intro z hz hz'
  simp only [Pi.add_apply, e z hz hz', e' z hz hz']
  ring

lemma smul (h : Pay H c K) {r : ℝ} (hr : 0 ≤ r) : Pay H (r • c) (r*K) := by
  have a {x : ℝ} (hx : |x| ≤ K) : |r*x| ≤ r*K := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hx hr
  obtain ⟨u,hu⟩ := h
  refine ⟨r • u, hu.harm.smul r, fun _ h ↦ a (hu.bound _ h), ?_⟩
  intro i
  obtain ⟨v,hv,b,e⟩ := hu.regular i
  refine ⟨r • v, hv.smul r, fun _ h ↦ a (b _ h), ?_⟩
  intro z hz hz'
  simp only [Pi.smul_apply, smul_eq_mul, e z hz hz']
  ring

lemma sum {α : Type} (s : Finset α) {b : α → ι → ℝ} {L : α → ℝ}
    (h : ∀ t ∈ s, Pay H (b t) (L t)) :
    Pay H (∑ t ∈ s, b t) (∑ t ∈ s, L t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero H
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ h' ↦ h _ (Finset.mem_insert_of_mem h'))

/-- Potentials on a subconfiguration count as potentials on the large one. -/
lemma enlarge {α : Type} (f : α ↪ ι) (h : Pay (H.reindex f) (c ∘ f) K)
    (hc : ∀ i, i ∉ range f → c i = 0) : Pay H c K := by
  obtain ⟨u,hu⟩ := h
  refine ⟨u, hu.harm.mono (fun _ hx t ↦ hx (f t)), ?_, ?_⟩
  · intro x hx
    apply hu.bound
    exact (H.reindex f).mem_outside.mpr fun t ↦ H.mem_outside.mp hx (f t)
  intro i
  by_cases hi : i ∈ range f
  · obtain ⟨t,rfl⟩ := hi
    exact hu.regular t
  have ho (z) (hz : ‖z‖ ≤ 1) : (H.hole i).map z ∈ (H.reindex f).outside := by
    rw [(H.reindex f).mem_outside]
    intro t ht
    have hn : i ≠ f t := by rintro rfl; exact hi ⟨_,rfl⟩
    exact H.room_one.ne_other le_rfl hz hn ((H.hole (f t)).inside_subset ht)
  refine ⟨u ∘ (H.hole i).map, ?_, fun z hz ↦ hu.bound _ (ho z hz), by simp [hc i hi]⟩
  intro z hz
  have hz := mem_closedBall_zero_iff.mp hz
  exact (hu.harm _ (outside_punctured _ (ho z hz))).comp (chart_hol H i hz)

end Pay

end Metric

/-! ## Uniform oscillation via Harnack (also used for convergence) -/

section Osc

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}

/-- Complete Harnack graph; will be used with only two disks. -/
def Complete (H : Config X ι) (K : ℝ) : Prop := ∀ i j, Edge H K i j

lemma exp_neg_half {N : ℝ} (h : 1 ≤ N) : Real.exp (-N) < 1/2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) <| lt_of_le_of_lt (show 2 ≤ N+1 by linarith)
    (Real.add_one_lt_exp (by linarith))

variable [Fintype ι]

/-- Normalization for a harmonic potential cut off at radius exp(−N).
For convenience defined continuously also inside the cutoff. -/
structure Normal (H : Config X ι) (N : ℝ) (u : X → ℝ) : Prop where
  cont : Continuous u
  harm : HarmOn u (clear H (Real.exp (-N)))
  mean : ∑ i, Real.circleAverage (u ∘ (H.hole i).map) 0 1 = 0

variable {H : Config X ι} {K N : ℝ} {u v : X → ℝ}

namespace Normal

lemma mono (hu : Normal H N u) {N' : ℝ} (h : N' ≤ N) : Normal H N' u :=
  ⟨hu.cont, hu.harm.mono (clear_anti H (Real.exp_le_exp.mpr (neg_le_neg h))), hu.mean⟩

lemma int (hu : Normal H N u) (i : ι) : CircleIntegrable (u ∘ (H.hole i).map) 0 1 :=
  ContinuousOn.circleIntegrable zero_le_one <| hu.cont.comp_continuousOn <|
    (H.hole i).map.continuousOn.mono (sphere_subset_closedBall.trans (H.hole i).domain)

lemma sub (hu : Normal H N u) (hv : Normal H N v) : Normal H N (u-v) := by
  refine ⟨hu.cont.sub hv.cont, hu.harm.sub hv.harm, ?_⟩
  calc ∑ i, Real.circleAverage ((u-v) ∘ (H.hole i).map) 0 1
    _ = ∑ i, (Real.circleAverage (u ∘ (H.hole i).map) 0 1 -
        Real.circleAverage (v ∘ (H.hole i).map) 0 1) :=
      Finset.sum_congr rfl fun i _ ↦ Real.circleAverage_sub (hu.int i) (hv.int i)
    _ = 0 := by rw [Finset.sum_sub_distrib, hu.mean, hv.mean, sub_self]

lemma neg (hu : Normal H N u) : Normal H N (-u) := by
  have h : Normal H N (fun _ ↦ (0 : ℝ)) :=
    ⟨continuous_const,harmOn_const,by simp [Function.comp_def, Real.circleAverage_const]⟩
  rw [← zero_sub]
  exact h.sub hu

variable [Nonempty ι]

lemma nonneg_of_bound (hu : Normal H N u) {M : ℝ}
    (hb : ∀ i, ∀ x ∈ (H.hole i).edge, u x ≤ M) : 0 ≤ M := by
  have h : (0 : ℝ) ≤ ∑ _ : ι, M := by
    calc
      0 = ∑ i, Real.circleAverage (u ∘ (H.hole i).map) 0 1 := hu.mean.symm
      _ ≤ ∑ _ : ι, M := Finset.sum_le_sum fun i _ ↦
        Real.circleAverage_mono_on_of_le_circle (hu.int i) (by
          rw [abs_one]; exact fun z hz ↦ hb i _ ⟨z,hz,rfl⟩)
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (by simp; positivity)

end Normal

omit [Fintype ι] in
lemma half_lower {r : ℝ} (hr : 1/2 ≤ r) : -1 ≤ Real.log r := by
  have := (exp_neg_half (N:=1) le_rfl).le.trans hr
  simpa using Real.log_le_log (Real.exp_pos _) this

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] [Nonempty ι]

lemma upper (hN : 1 ≤ N) (hu : Normal H N u) (hK : Complete H K)
    {C : ℝ} (hC : 0 ≤ C)
    (c : ι → ℝ) (hc : ∀ i, -C ≤ c i)
    (hi : ∀ i z, ‖z‖ = Real.exp (-N) → u ((H.hole i).map z) ≤ c i * (-N)) :
    (∀ x ∈ H.outside, u x ≤ K*C) ∧
    ∀ i z, Real.exp (-N) ≤ ‖z‖ → ‖z‖ ≤ 1 →
      u ((H.hole i).map z) - c i * Real.log ‖z‖ ≤ K*C := by
  have hhalf := exp_neg_half hN
  obtain ⟨j,a,ha,hmax⟩ := outside_max H
    (hu.harm.subOn.mono (outside_clear H (lt_trans hhalf (by norm_num))))
  let m := u a
  have hm : 0 ≤ m := hu.nonneg_of_bound (fun i _ hx ↦ hmax _ (H.edge_subset i hx))
  -- Regular part bounds, so m+C−u is nonnegative through half annuli.
  have reg (i) (z) (hz : Real.exp (-N) ≤ ‖z‖) (hz' : ‖z‖ ≤ 1) :
      u ((H.hole i).map z) - c i * Real.log ‖z‖ ≤ m := by
    refine annulus_log (Real.exp_pos _) _ (u:=u ∘ (H.hole i).map) ?_ ?_ ?_ ?_ hz hz'
    · exact hu.cont.comp_continuousOn fun _ h ↦
        (chart_hol H i h.2).continuousAt.continuousWithinAt
    · exact fun _ h h' ↦
        (hu.harm _ (clear_chart H i h'.le h)).1.comp (chart_hol H i h'.le)
    · exact fun z hz ↦ hmax _ (H.edge_subset i ⟨z,by simpa,rfl⟩)
    · intro z hz
      rw [Real.log_exp]
      exact (sub_nonpos.mpr (hi i z hz)).trans hm
  let p := fun x ↦ m + C - u x
  have hp : HarmOn p (exterior H (1/2)) :=
    harmOn_const.sub (hu.harm.mono (exterior_clear H hhalf))
  have pn : ∀ x ∈ exterior H (1/2), 0 ≤ p x := by
    intro x hx
    refine sub_nonneg.mpr ?_
    rcases exterior_cases H hx with h|⟨i,z,hz,hz',rfl⟩
    · exact (hmax x h).trans (le_add_of_nonneg_right hC)
    · calc
        _ ≤ m + c i * Real.log ‖z‖ := sub_le_iff_le_add.mp (reg i z (hhalf.le.trans hz) hz')
        _ ≤ m + -C * Real.log ‖z‖ := by
          exact add_le_add le_rfl <| mul_le_mul_of_nonpos_right (hc i)
            (Real.log_nonpos (norm_nonneg _) hz')
        _ ≤ m + C := by nlinarith [half_lower hz]
  -- Harnack on the maximizing and arbitrary unit circles.
  have pm : p a = C := by simp [p, m]
  have osc (i) (x) (hx : x ∈ (H.hole i).edge) : -u x ≤ K*C - m := by
    have h := hK i j p hp pn x (.inl hx) a (.inr ha)
    rw [pm] at h
    dsimp only [p] at h
    linarith
  have hm' := sub_nonneg.mp (hu.neg.nonneg_of_bound osc)
  exact ⟨fun _ h ↦ (hmax _ h).trans hm', fun _ _ h h' ↦ (reg _ _ h h').trans hm'⟩

/-- Singular terms with given coefficients match exactly at inner circles. -/
structure Approx (H : Config X ι) (c : ι → ℝ) (N : ℝ) (u : X → ℝ) : Prop where
  depth : 1 ≤ N
  normal : Normal H N u
  inner (i : ι) (z : ℂ) : ‖z‖ = Real.exp (-N) → u ((H.hole i).map z) = c i * (-N)

variable {c : ι → ℝ}

lemma Approx.bounds (hu : Approx H c N u) (hK : Complete H K) (hc : ∀ i, |c i| ≤ 1) :
    (∀ x ∈ H.outside, |u x| ≤ K) ∧
    ∀ i z, Real.exp (-N) ≤ ‖z‖ → ‖z‖ ≤ 1 →
      |u ((H.hole i).map z) - c i * Real.log ‖z‖| ≤ K := by
  have pos := upper hu.depth hu.normal hK zero_le_one c
    (fun i ↦ (abs_le.mp (hc i)).1) (fun _ _ h ↦ (hu.inner _ _ h).le)
  have neg := upper hu.depth hu.normal.neg hK zero_le_one (fun i ↦ -c i)
    (fun i ↦ neg_le_neg (abs_le.mp (hc i)).2)
    (fun _ _ h ↦ by rw [Pi.neg_apply, hu.inner _ _ h, neg_mul])
  rw [mul_one] at pos neg
  refine ⟨fun _ h ↦ abs_le.mpr ⟨neg_le.mp (neg.1 _ h),pos.1 _ h⟩,?_⟩
  intro i z hz hz'
  refine abs_le.mpr ⟨neg_le.mp ?_, pos.2 i z hz hz'⟩
  simpa only [Pi.neg_apply, neg_mul, ← neg_sub'] using neg.2 i z hz hz'

/-- Use `upper` on the difference; inner bound follows by cancellation
of the singular terms. -/
lemma difference {n m : ℝ} (hu : Approx H c n u) (hv : Approx H c m v)
    (hK : Complete H K) (hk : 0 ≤ K) (hc : ∀ i, |c i| ≤ 1)
    (hN : 1 ≤ N) (hn : N ≤ n) (hm : N ≤ m)
    {r : ℝ} (hr : Real.exp (-N) ≤ r) (hr' : r ≤ 1)
    {x : X} (hx : x ∈ exterior H r) :
    u x - v x ≤ (K - Real.log r) * (2*K/N) := by
  have Npos : 0 < N := one_pos.trans_le hN
  let C := 2*K/N
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨ho,hi⟩ := upper hN ((hu.normal.mono hn).sub (hv.normal.mono hm)) hK hC
    (fun _ ↦ -C) (fun _ ↦ le_rfl) (by
      intro i z hz
      have hz' := hz.le.trans (hr.trans hr')
      have hu' := (hu.bounds hK hc).2 i z (by simpa [hz]) hz'
      have hv' := (hv.bounds hK hc).2 i z (by simpa [hz]) hz'
      rw [Pi.sub_apply, neg_mul_neg, show C*N = 2*K from div_mul_cancel₀ _ Npos.ne']
      linarith [(abs_le.mp hu').2, (abs_le.mp hv').1])
  change _ ≤ _ * C
  have hr0 := (Real.exp_pos _).trans_le hr
  rcases exterior_cases H hx with h|⟨i,z,hz,hz',rfl⟩
  · exact (ho x h).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_nonpos hr0.le hr']) hC)
  · have he := hi i z (hr.trans hz) hz'
    rw [Pi.sub_apply] at he
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hr0 hz) hC]

end Osc

/-! ## Degree-zero construction for potentials -/

section Limit

variable {X : Type} [TopologicalSpace X] [Surface X] {ι : Type}
variable [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [Fintype ι] [Nonempty ι]
  {c : ι → ℝ} {K : ℝ}

/-- Dirichlet approximant: prescribe the singular terms exactly
on inner circles. Since the coefficients sum to zero, this
automatically gives a normalization even *far* from the poles:
sum of means on unit circles vanishes, by annular harmonicity
and conservation of flux. -/
lemma approximant (H : Config X ι) (h : ∑ i, c i = 0) {N : ℝ} (hN : 1 ≤ N) :
    ∃ u, Approx H c N u := by
  let := Surface.metric X
  let : GoodMetric X := Surface.goodMetric_metric
  let r := Real.exp (-N)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r ≤ 1 := (exp_neg_half hN).le.trans (by norm_num)
  have he : r * Real.exp N = 1 := by simp [r, ← Real.exp_add]
  let S := shrink H hr hr'
  let d i := c i * (-N)
  refine ⟨S.paint d, hN, ⟨S.paint_continuous d, ?_, ?_⟩, ?_⟩
  · rw [← shrink_free H hr hr']
    exact S.paint_harm d
  · have he' : (r : ℂ) * Real.exp N = 1 := by exact_mod_cast he
    have avg (i : ι) :
        Real.circleAverage (S.paint d ∘ (H.hole i).map) 0 1 = d i + N * S.slope d i := by
      have a := S.average_paint d (zero_le_one.trans hN) (shrink_room H hr hr' he.le) i
      rw [Real.circleAverage_eq_circleAverage_zero_one] at a
      simpa only [S, Function.comp_def, add_zero, shrink_map, zoom_apply,
        ← mul_assoc, he', one_mul] using a
    have hs := S.sum_slope d
    rw [finsum_eq_sum_of_fintype] at hs
    simp_rw [avg]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp [d, ← Finset.sum_mul, h]
  · intro i z hz
    refine S.paint_disk d i ((S.hole i).edge_subset ?_)
    rw [shrink_edge]
    exact ⟨z, by simpa [r], rfl⟩

variable {H : Config X ι}

lemma approx_cauchy (hK : Complete H K) (hk : 0 ≤ K) (hc : ∀ i, |c i| ≤ 1)
    {U : ℝ → X → ℝ} (hu : ∀ n, 1 ≤ n → Approx H c n (U n))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    UniformCauchySeqOn U atTop (exterior H r) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have t : Tendsto (fun N ↦ (K - Real.log r) * (2*K/N)) atTop (𝓝 0) := by
    have t : Tendsto (fun N ↦ 2*K/N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using t.const_mul (K - Real.log r)
  obtain ⟨N,hN,h₁,h₂⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hr)).and
      (t.eventually (gt_mem_nhds hε)))).exists
  refine ⟨N,?_⟩
  intro n hn m hm x hx
  have hu₁ := hu n (hN.trans hn)
  have hu₂ := hu m (hN.trans hm)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨(difference hu₁ hu₂ hK hk hc hN hn hm h₁ hr' hx).trans_lt h₂,
    (difference hu₂ hu₁ hK hk hc hN hm hn h₁ hr' hx).trans_lt h₂⟩

/-- The degree-zero construction and regular-part estimates. -/
theorem degree_zero (h : ∑ i, c i = 0)
    (hK : Complete H K) (hk : 0 ≤ K) (hc : ∀ i, |c i| ≤ 1) :
    Pay H c K := by
  choose! U hu using fun N ↦ approximant H h (N:=N)
  let u x := limUnder atTop fun n ↦ U n x
  have e : ∀ᶠ n in atTop, Approx H c n (U n) := by
    filter_upwards [eventually_ge_atTop 1] using hu
  have conv {x} (hx : x ∈ punctured H) :
      Tendsto (fun n ↦ U n x) atTop (𝓝 (u x)) := by
    obtain ⟨r,hr,hr',hx⟩ := exists_clear H hx
    exact ((approx_cauchy hK hk hc hu hr hr').cauchySeq (clear_exterior H hx)).tendsto_limUnder
  have harm : HarmOn u (punctured H) := by
    intro x hx
    obtain ⟨r,hr,hr',hx⟩ := exists_clear H hx
    have ho := clear_open H hr'
    have tu : TendstoUniformlyOn U u atTop (clear H r) :=
      ((approx_cauchy hK hk hc hu hr hr').tendstoUniformlyOn_of_tendsto
        (fun _ hx ↦ conv (exterior_punctured H hr hx))).mono (clear_exterior H)
    have eh : ∀ᶠ n in atTop, HarmOn (U n) (clear H r) := by
      filter_upwards [e, Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hr)]
        with n hn hn' using hn.normal.harm.mono (clear_anti H hn')
    constructor
    · exact subOn_of_limit ho (eh.mono fun _ a ↦ a.subOn) tu.tendstoLocallyUniformlyOn x hx
    · exact subOn_of_limit (F := -U) ho (eh.mono fun _ a ↦ a.neg.subOn)
        tu.neg.tendstoLocallyUniformlyOn x hx
  refine ⟨u, harm, fun x hx ↦ le_of_tendsto (conv (outside_punctured H hx)).abs
    (e.mono fun _ a ↦ (a.bounds hK hc).1 x hx), ?_⟩
  intro i
  let w := fun z ↦ u ((H.hole i).map z) - c i * Real.log ‖z‖
  have wh : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → HarmAt w z := by
    intro z hz hz'
    exact ((harm _ (punctured_chart H i hz' (norm_pos_iff.mp hz))).comp
      (chart_hol H i hz')).fun_sub (coefficient_log (c i) hz)
  have wb : ∀ z, 0 < ‖z‖ → ‖z‖ ≤ 1 → |w z| ≤ K := by
    intro z hz hz'
    refine le_of_tendsto ((conv (punctured_chart H i hz' (norm_pos_iff.mp hz))).sub_const
      (c i * Real.log ‖z‖)).abs ?_
    filter_upwards [e, Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hz)]
      with n hn hn' using (hn.bounds hK hc).2 i z hn' hz'
  obtain ⟨v,vh,ve,vb⟩ := removal wh wb
  exact ⟨v,vh,vb,fun z hz _ ↦ by rw [ve z hz]; simp [w]⟩

end Limit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Interp.Dipole
