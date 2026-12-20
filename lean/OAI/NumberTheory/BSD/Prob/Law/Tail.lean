module

public import OAI.NumberTheory.BSD.Prob.Law.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.Layercake
import OAI.NumberTheory.RankCircuits.Cash
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tails of integrable laws and stochastic dominance
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace OAI.NumberTheory.BSD.Law

variable {m n : Law} {s : ℝ}

/-! ## Residual derivative API -/

lemma call_deriv_left (m : Law) (s : ℝ) :
    HasDerivWithinAt m.call (-m.tail' s) (Iio s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (m.secant_left s).neg.congr
  intro t
  rw [slope_def_field]
  cash

lemma call_deriv_right (m : Law) (s : ℝ) :
    HasDerivWithinAt m.call (-m.tail s) (Ioi s) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  apply (m.secant_right s).neg.congr
  intro t
  rw [slope_def_field]
  cash

lemma call_deriv (h : m.tail s = m.tail' s) :
    HasDerivAt m.call (-m.tail s) s := by
  rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · rw [h]
    exact (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Iio s by simp)).mp (m.call_deriv_left s)
  · exact (hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s by simp)).mp (m.call_deriv_right s)

lemma call_diff_iff : DifferentiableAt ℝ m.call s ↔ m.tail s = m.tail' s := by
  refine ⟨fun h => ?_, fun h => (call_deriv h).differentiableAt⟩
  have both {S : Set ℝ} {r : ℝ} (hs : s ∉ S) [(𝓝[S] s).NeBot]
      (hr : HasDerivWithinAt m.call (-r) S s) : deriv m.call s = -r :=
    tendsto_nhds_unique ((hasDerivWithinAt_iff_tendsto_slope' hs).mp
      h.hasDerivAt.hasDerivWithinAt) ((hasDerivWithinAt_iff_tendsto_slope' hs).mp hr)
  exact neg_injective ((both (by simp) (m.call_deriv_right s)).symm.trans
    (both (by simp) (m.call_deriv_left s)))

lemma countable_jumps (m : Law) : {s | m.tail s ≠ m.tail' s}.Countable := by
  apply (countable_meas_le_ne_meas_lt m.μ id).mono
  intro s h e
  exact h (congrArg ENNReal.toReal e.symm)

lemma jump (m : Law) (s : ℝ) : m.tail' s - m.tail s = m.μ.real {s} := by
  rw [tail', tail, ← measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi]
  congr 1; ext; simp

lemma noJump_iff : m.tail s = m.tail' s ↔ m.μ {s} = 0 := by
  rw [eq_comm, ← sub_eq_zero, jump, measureReal_eq_zero_iff]

private lemma ray_tendsto (m : Law) {l : Filter ℝ} [l.IsCountablyGenerated]
    {S : ℝ → Set ℝ} {R : Set ℝ} (hS : ∀ t, MeasurableSet (S t)) (hR : MeasurableSet R)
    (h : ∀ x, ∀ᶠ t in l, x ∈ S t ↔ x ∈ R) :
    Tendsto (fun t => m.μ.real (S t)) l (𝓝 (m.μ.real R)) := by
  classical
  suffices Tendsto (fun t => ∫ x, (S t).indicator (fun _ => (1 : ℝ)) x ∂m.μ)
      l (𝓝 (∫ x, R.indicator (fun _ => (1 : ℝ)) x ∂m.μ)) by
    simpa [integral_indicator_const, hS, hR] using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun t => (measurable_const.indicator (hS t)).aestronglyMeasurable)
    (.of_forall fun t => .of_forall fun x => by rw [indicator_apply]; split <;> simp)
    (integrable_const _)
  exact .of_forall fun x =>
    tendsto_const_nhds.congr' ((h x).mono fun t ht => by simp [indicator_apply, ht])

lemma tail_left (m : Law) (s : ℝ) :
    Tendsto m.tail (𝓝[<] s) (𝓝 (m.tail' s)) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ioi) measurableSet_Ici
  intro x
  simp only [mem_Ioi, mem_Ici]
  rcases lt_or_ge x s with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t (ht : x < t)
    grind
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < s)
    grind

lemma tail_right (m : Law) (s : ℝ) :
    Tendsto m.tail (𝓝[>] s) (𝓝 (m.tail s)) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ioi) measurableSet_Ioi
  intro x
  simp only [mem_Ioi]
  rcases lt_or_ge s x with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t (ht : t < x)
    grind
  · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    grind

lemma tail'_left (m : Law) (s : ℝ) :
    Tendsto m.tail' (𝓝[<] s) (𝓝 (m.tail' s)) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ici) measurableSet_Ici
  intro x
  simp only [mem_Ici]
  rcases lt_or_ge x s with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with t (ht : x < t)
    grind
  · filter_upwards [self_mem_nhdsWithin] with t (ht : t < s)
    grind

lemma tail'_right (m : Law) (s : ℝ) :
    Tendsto m.tail' (𝓝[>] s) (𝓝 (m.tail s)) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ici) measurableSet_Ioi
  intro x
  simp only [mem_Ioi, mem_Ici]
  rcases lt_or_ge s x with h|h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with t (ht : t < x)
    grind
  · filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
    grind

lemma tail_atTop (m : Law) : Tendsto m.tail atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := m.μ)]
  apply m.ray_tendsto (fun _ => measurableSet_Ioi) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  simp; grind

lemma tail_atBot (m : Law) : Tendsto m.tail atBot (𝓝 m.mass) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ioi) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  simp; grind

lemma tail'_atTop (m : Law) : Tendsto m.tail' atTop (𝓝 0) := by
  rw [← measureReal_empty (μ := m.μ)]
  apply m.ray_tendsto (fun _ => measurableSet_Ici) MeasurableSet.empty
  intro x
  filter_upwards [eventually_gt_atTop x] with t ht
  simp; grind

lemma tail'_atBot (m : Law) : Tendsto m.tail' atBot (𝓝 m.mass) := by
  apply m.ray_tendsto (fun _ => measurableSet_Ici) MeasurableSet.univ
  intro x
  filter_upwards [eventually_lt_atBot x] with t ht
  simp; grind

lemma ext_tail (h : ∀ s, m.tail s = n.tail s) : m = n :=
  ext_tail' fun s => tendsto_nhds_unique (m.tail_left s) ((n.tail_left s).congr fun t => (h t).symm)

lemma tail'_le_iff : m.tail' ≤ n.tail' ↔ m.tail ≤ n.tail :=
  ⟨fun h s => le_of_tendsto_of_tendsto' (m.tail'_right s) (n.tail'_right s) h,
   fun h s => le_of_tendsto_of_tendsto' (m.tail_left s) (n.tail_left s) h⟩

lemma mass_le_of_tail_le (h : m.tail ≤ n.tail) : m.mass ≤ n.mass :=
  le_of_tendsto_of_tendsto' m.tail_atBot n.tail_atBot h

lemma upperReal_le_of_tail_le (h : m.tail ≤ n.tail) {S : Set ℝ} (hS : IsUpperSet S) :
    m.μ.real S ≤ n.μ.real S := by
  rcases eq_empty_or_nonempty S with hr|hr
  · simp [hr]
  by_cases allS : ∀ x, x ∈ S
  · rw [show S = univ by ext; simp [allS]]
    exact mass_le_of_tail_le h
  obtain ⟨x,hx⟩ := not_forall.mp allS
  have hb : BddBelow S := ⟨x, fun y hy => le_of_not_gt (fun h => hx (hS h.le hy))⟩
  by_cases ha : sInf S ∈ S
  · have e : S = Ici (sInf S) := Set.Subset.antisymm (fun _ hy => csInf_le hb hy) (hS.Ici_subset ha)
    rw [e]
    exact tail'_le_iff.mpr h _
  · have e : S = Ioi (sInf S) := by
      ext y
      constructor
      · intro hy
        exact lt_of_le_of_ne (csInf_le hb hy) (fun h => ha (h.symm ▸ hy))
      · intro hy
        obtain ⟨x,hx,lt⟩ := exists_lt_of_csInf_lt hr (mem_Ioi.mp hy)
        exact hS lt.le hx
    rw [e]
    exact h _

lemma upper_le_of_tail_le (h : m.tail ≤ n.tail) {S : Set ℝ} (hS : IsUpperSet S) :
    m.μ S ≤ n.μ S := by
  rw [← ofReal_measureReal, ← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (upperReal_le_of_tail_le h hS)

lemma integral_le_of_tail_le_nonneg (h : m.tail ≤ n.tail) {f : ℝ → ℝ}
    (hf : Monotone f) (hf0 : 0 ≤ f) (hm : Integrable f m.μ) (hn : Integrable f n.μ) :
    (∫ x, f x ∂m.μ) ≤ ∫ x, f x ∂n.μ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg hf0),
    ofReal_integral_eq_lintegral_ofReal hm (.of_forall hf0),
    ofReal_integral_eq_lintegral_ofReal hn (.of_forall hf0),
    lintegral_eq_lintegral_meas_lt m.μ (.of_forall hf0) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt n.μ (.of_forall hf0) hn.aemeasurable]
  exact lintegral_mono fun _ => upper_le_of_tail_le h
    (fun _ _ hxy hx => lt_of_lt_of_le hx (hf hxy))

lemma call_le_of_tail_le (h : m.tail ≤ n.tail) : m.call ≤ n.call :=
  fun _ => integral_le_of_tail_le_nonneg h
    (fun _ _ h => max_le_max (sub_le_sub_right h _) le_rfl)
    (fun _ => le_max_right ..) (m.call_int _) (n.call_int _)

lemma rev_tail_le_of_tail_le (h : m.tail ≤ n.tail) (hm : m.mass = n.mass) :
    n.rev.tail ≤ m.rev.tail := by
  intro s; rw [tail_rev, tail_rev, hm]; gcongr
  exact tail'_le_iff.mpr h _

lemma put_le_of_tail_le (h : m.tail ≤ n.tail) (hm : m.mass = n.mass) : n.put ≤ m.put :=
  fun s => by simpa using call_le_of_tail_le (rev_tail_le_of_tail_le h hm) (-s)

lemma mean_le_of_tail_le (h : m.tail ≤ n.tail) (hm : m.mass = n.mass) : m.mean ≤ n.mean := by
  cash [call_le_of_tail_le h 0, put_le_of_tail_le h hm 0, m.call_sub_put 0, n.call_sub_put 0]

lemma eq_of_tail_le (h : m.tail ≤ n.tail) (hm : m.mass = n.mass) (he : n.mean ≤ m.mean) :
    m = n :=
  ext_call fun s => by cash [call_le_of_tail_le h s, put_le_of_tail_le h hm s,
                             m.call_sub_put s, n.call_sub_put s]

lemma call_sub_le_of_tail_le (h : m.tail ≤ n.tail) {s t : ℝ} (hst : s ≤ t) :
    m.call s - m.call t ≤ n.call s - n.call t := by
  rw [call, call, call, call, ← integral_sub (m.call_int s) (m.call_int t),
    ← integral_sub (n.call_int s) (n.call_int t)]
  exact integral_le_of_tail_le_nonneg h
    (fun x y hxy => by cash) (fun x => by change (0 : ℝ) ≤ _; cash)
    ((m.call_int s).sub (m.call_int t)) ((n.call_int s).sub (n.call_int t))

lemma tail_le_iff_call_sub_le :
    m.tail ≤ n.tail ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → m.call s - m.call t ≤ n.call s - n.call t :=
  ⟨fun h _ _ => call_sub_le_of_tail_le h, fun h s =>
    le_of_tendsto_of_tendsto (m.secant_right s) (n.secant_right s) <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : s < t)
      exact div_le_div_of_nonneg_right (h ht.le) (sub_nonneg.mpr ht.le)⟩

lemma call_mul_le_left (k : Law) (h : m.call ≤ n.call) : (k*m).call ≤ (k*n).call :=
  fun s => by
    rw [call_mul, call_mul]
    exact integral_mono (k.call_mul_int m s) (k.call_mul_int n s) (fun _ => h _)

lemma call_mul_le {p q : Law} (h : m.call ≤ n.call) (h' : p.call ≤ q.call) :
    (m*p).call ≤ (n*q).call :=
  (call_mul_le_left _ h').trans (by simpa [mul_comm] using call_mul_le_left q h)

lemma put_mul_le_left (k : Law) (h : m.put ≤ n.put) : (k*m).put ≤ (k*n).put :=
  fun s => by
    rw [put_mul, put_mul]
    exact integral_mono (k.put_mul_int m s) (k.put_mul_int n s) (fun _ => h _)

lemma put_mul_le {p q : Law} (h : m.put ≤ n.put) (h' : p.put ≤ q.put) :
    (m*p).put ≤ (n*q).put :=
  (put_mul_le_left _ h').trans (by simpa [mul_comm] using put_mul_le_left q h)

lemma tail_mul_le_left (k : Law) (h : m.tail ≤ n.tail) : (k*m).tail ≤ (k*n).tail := by
  apply tail_le_iff_call_sub_le.mpr
  intro s t hst
  rw [call_mul, call_mul, call_mul, call_mul,
    ← integral_sub (k.call_mul_int m s) (k.call_mul_int m t),
    ← integral_sub (k.call_mul_int n s) (k.call_mul_int n t)]
  exact integral_mono ((k.call_mul_int m s).sub (k.call_mul_int m t))
    ((k.call_mul_int n s).sub (k.call_mul_int n t))
    (fun _ => call_sub_le_of_tail_le h (sub_le_sub_right hst _))

lemma tail_mul_le {p q : Law} (h : m.tail ≤ n.tail) (h' : p.tail ≤ q.tail) :
    (m*p).tail ≤ (n*q).tail :=
  (tail_mul_le_left _ h').trans (by simpa [mul_comm] using tail_mul_le_left q h)

lemma tail_mono_measure (h : m ≤ n) : m.tail ≤ n.tail := fun s =>
  ENNReal.toReal_mono (by finiteness) (μ_le.mpr h _)

lemma call_mono_measure (h : m ≤ n) : m.call ≤ n.call :=
  call_le_of_tail_le (tail_mono_measure h)

lemma put_mono_measure (h : m ≤ n) : m.put ≤ n.put :=
  fun s => integral_mono_measure (μ_le.mpr h) (.of_forall fun _ => le_max_right ..) (n.put_int s)

lemma mass_mono (h : m ≤ n) : m.mass ≤ n.mass :=
  mass_le_of_tail_le (tail_mono_measure h)

/-! ## Splitting at a strike -/

lemma restrict_le (m : Law) (S : Set ℝ) : m.restrict S ≤ m := Measure.restrict_le_self

lemma restrict_compl (m : Law) {S : Set ℝ} (hS : MeasurableSet S) :
    m.restrict S + m.restrict Sᶜ = m :=
  μ_injective (Measure.restrict_add_restrict_compl hS)

lemma restrict_Ioi_add (m : Law) (s : ℝ) : m.restrict (Ioi s) + m.restrict (Iic s) = m := by
  simpa using m.restrict_compl (measurableSet_Ioi (a := s))

lemma restrict_Ici_add (m : Law) (s : ℝ) : m.restrict (Ici s) + m.restrict (Iio s) = m := by
  simpa using m.restrict_compl (measurableSet_Ici (a := s))

lemma restrict_Ici_lower (m : Law) (s : ℝ) : (m.restrict (Ici s)).Lower s :=
  ae_restrict_mem measurableSet_Ici

lemma restrict_Iic_upper (m : Law) (s : ℝ) : (m.restrict (Iic s)).Upper s :=
  ae_restrict_mem measurableSet_Iic

lemma restrict_Ioi_lower (m : Law) (s : ℝ) : (m.restrict (Ioi s)).Lower s :=
  (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => le_of_lt h)

lemma restrict_Iio_upper (m : Law) (s : ℝ) : (m.restrict (Iio s)).Upper s :=
  (ae_restrict_mem measurableSet_Iio).mono (fun _ h => le_of_lt h)

lemma call_eq_of_high {k : Law} (h : m + n = k) (hn : n.Upper s) {t : ℝ} (hst : s ≤ t) :
    m.call t = k.call t := by rw [← h, call_add, hn.call hst, add_zero]

lemma put_eq_of_low {k : Law} (h : m + n = k) (hm : m.Lower s) {t : ℝ} (hst : t ≤ s) :
    n.put t = k.put t := by rw [← h, put_add, hm.put hst, zero_add]

lemma call_split {k : Law} (h : m + n = k) (hm : m.Lower s) (hn : n.Upper s) :
    k.call s = m.mean - s * m.mass := by
  rw [← call_eq_of_high h hn le_rfl, ← call_sub_put, hm.put le_rfl, sub_zero]

lemma call_eq_open (m : Law) (s : ℝ) :
    m.call s = (m.restrict (Ioi s)).mean - s * m.tail s := by
  simpa [tail] using call_split (m.restrict_Ioi_add s)
    (m.restrict_Ioi_lower s) (m.restrict_Iic_upper s)

lemma call_eq_closed (m : Law) (s : ℝ) :
    m.call s = (m.restrict (Ici s)).mean - s * m.tail' s := by
  simpa [tail'] using call_split (m.restrict_Ici_add s)
    (m.restrict_Ici_lower s) (m.restrict_Iio_upper s)

lemma split_unique {m' n' k : Law} (h : m+n = k) (hm : m.Lower s) (hn : n.Upper s)
    (h' : m'+n' = k) (hm' : m'.Lower s) (hn' : n'.Upper s) (eq : m.mass = m'.mass) :
    m = m' ∧ n = n' := by
  have H : m = m' := by
    refine ext_call fun t => ?_
    rcases le_total s t with hst|hst
    · rw [call_eq_of_high h hn hst, call_eq_of_high h' hn' hst]
    · cash [call_split h hm hn, call_split h' hm' hn', m.call_sub_put t, m'.call_sub_put t,
        hm.put hst, hm'.put hst]
  refine ⟨H, ext_call fun t => ?_⟩
  apply add_left_cancel (a := m.call t)
  rw [← call_add, h, H, ← call_add, h']

lemma split_eq_open {k : Law} (h : m+n = k) (hm : m.Lower s) (hn : n.Upper s)
    (eq : m.mass = k.tail s) : m = k.restrict (Ioi s) ∧ n = k.restrict (Iic s) :=
  split_unique h hm hn (k.restrict_Ioi_add s) (k.restrict_Ioi_lower s)
    (k.restrict_Iic_upper s) (by simpa [tail] using eq)

lemma split_eq_closed {k : Law} (h : m+n = k) (hm : m.Lower s) (hn : n.Upper s)
    (eq : m.mass = k.tail' s) : m = k.restrict (Ici s) ∧ n = k.restrict (Iio s) :=
  split_unique h hm hn (k.restrict_Ici_add s) (k.restrict_Ici_lower s)
    (k.restrict_Iio_upper s) (by simpa [tail'] using eq)

end OAI.NumberTheory.BSD.Law
