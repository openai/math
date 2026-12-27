module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Trace

/-!
# Call traces

Trace of the positive part over a threshold, and the corresponding
tail size, by differentiation. This is useful for arguments with
recovery and equality in convex domination.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score

open MeasureTheory SharedCat Set Filter
open scoped Topology

variable {L : Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {f g : Score L}

def call (f : Score L) (t : ℝ) : ℝ :=
  (f ⊔ const t).trace - t * size (⊤ : L)

lemma call_low {t : ℝ} (h : const t ≤ f) :
    f.call t = f.trace - t * size (⊤ : L) := by
  rw [call, sup_eq_left.mpr h]

lemma call_high {t : ℝ} (h : f ≤ const t) :
    f.call t = 0 := by
  rw [call, sup_eq_right.mpr h, trace_const, sub_self]

lemma call_mono (hf : f.L1) (hg : g.L1) (h : f ≤ g) (t : ℝ) :
    f.call t ≤ g.call t :=
  sub_le_sub_right (trace_mono (hf.sup (.const t)) (hg.sup (.const t)) (sup_le_sup_right h _)) _

lemma call_nonneg (hf : f.L1) (t : ℝ) : 0 ≤ f.call t := by
  rw [call, ← trace_const, sub_nonneg]
  exact trace_mono (.const _) (hf.sup (.const t)) le_sup_right

lemma call_via_inf (hf : f.L1) (t : ℝ) :
    f.call t = f.trace - (f ⊓ const t).trace := by
  rw [call, ← trace_const]
  linarith [trace_sup_add_inf hf (.const t)]

lemma call_sub (hf : f.L1) (a b : ℝ) :
    f.call a - f.call b = ∫ t in a..b, size (f.level t) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, ← this _ _ (not_le.mp hab).le, neg_sub]
  rw [call_via_inf hf, call_via_inf hf, sub_sub_sub_cancel_left,
    trace_sub (hf.inf (.const _)) (hf.inf (.const _)),
    intervalIntegral.integral_of_le hab, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply Eventually.of_forall; intro t
  dsimp only
  rw [level_inf, level_inf, level_const, level_const]
  by_cases h : t ≤ a
  · simp [h,h.trans hab,not_lt.mpr h]
  by_cases k : t ≤ b
  · simp [h,k,not_le.mp h]
  · simp [h,k]

lemma call_interval {b : ℝ} (hf : f.L1) (h : f ≤ const b) (a : ℝ) :
    f.call a = ∫ t in a..b, size (f.level t) := by
  rw [← call_sub hf, call_high h, sub_zero]

omit [CompleteSpace L] in
lemma integrable_tail (f : Score L) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ size (f.level t)) volume a b :=
  (size_mono.comp_antitone f.antitone).intervalIntegrable

lemma call_slope_bounds (hf : f.L1) {a b : ℝ} (h : a < b) :
    (f.call a - f.call b) / (b-a) ∈ Icc (size (f.level b)) (size (f.strict a)) := by
  constructor
  · rw [le_div_iff₀' (sub_pos.mpr h), call_sub hf, ← smul_eq_mul,
        ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on h.le intervalIntegrable_const (f.integrable_tail ..)
      (fun t ht ↦ size_mono (f.antitone ht.2))
  · rw [div_le_iff₀' (sub_pos.mpr h), call_sub hf, ← smul_eq_mul,
        ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on_of_le_Ioo h.le (f.integrable_tail ..)
      intervalIntegrable_const (fun t ht ↦ size_mono (f.level_le_strict ht.1))

lemma tendsto_call_left (hf : f.L1) (b : ℝ) :
    Tendsto (fun a ↦ (f.call a - f.call b) / (b-a)) (𝓝[<] b) (𝓝 (size (f.level b))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((continuous_size.tendsto _).comp (f.tendsto_strict_left b)) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha using (call_slope_bounds hf ha).1
  · filter_upwards [self_mem_nhdsWithin] with a ha using (call_slope_bounds hf ha).2

lemma tendsto_call_right (hf : f.L1) (a : ℝ) :
    Tendsto (fun b ↦ (f.call a - f.call b) / (b-a)) (𝓝[>] a) (𝓝 (size (f.strict a))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((continuous_size.tendsto _).comp (f.tendsto_level_right a)) tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with b hb using (call_slope_bounds hf hb).1
  · filter_upwards [self_mem_nhdsWithin] with b hb using (call_slope_bounds hf hb).2

variable {L' : Type*} [CompleteLattice L'] [MetricSpace L'] [LengthLattice L'] [CompleteSpace L']
    {f' : Score L'}

lemma law_eq_iff_level :
    f.law = f'.law ↔ ∀ t, size (f.level t) = size (f'.level t) := by
  simp_rw [← law_Ici]
  exact ⟨fun h t ↦ by rw [h],
    fun h ↦ Measure.ext_of_Ici _ _ (fun a ↦
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h a))⟩

lemma call_congr (h : f.law = f'.law) (t : ℝ) : f.call t = f'.call t := by
  rw [call, call, trace, trace, law_sup_const, law_sup_const,
      ← f.law_univ, ← f'.law_univ, h]

lemma law_eq_iff_call (hf : f.L1) (hf' : f'.L1) :
    f.law = f'.law ↔ ∀ t, f.call t = f'.call t := by
  refine ⟨call_congr, fun h ↦ law_eq_iff_level.mpr fun t ↦ ?_⟩
  have ht := tendsto_call_left hf t
  simp only [h] at ht
  exact tendsto_nhds_unique ht (tendsto_call_left hf' t)

lemma law_eq_of_nonneg_call (hf : f.L1) (hf' : f'.L1)
    (hm : size (⊤ : L) = size (⊤ : L'))
    (h : 0 ≤ f) (h' : 0 ≤ f')
    (eq : ∀ t, 0 ≤ t → f.call t = f'.call t) :
    f.law = f'.law := by
  apply (law_eq_iff_call hf hf').mpr
  intro t
  obtain ht|ht := le_total 0 t
  · exact eq t ht
  · have e := eq 0 le_rfl
    rw [call_low h, call_low h', hm] at e
    rw [call_low ((const_mono ht).trans h), call_low ((const_mono ht).trans h'), hm]
    linarith


lemma call_op (f : Score L) (t : ℝ) :
    f.op.call t = -(f ⊓ const (-t)).trace - t * size (⊤ : L) := by
  rw [call, ← trace_op, op_inf, op_const, neg_neg, size_dual]
  simp


lemma upper_sum_le {t : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f ⊔ const t) + (g ⊔ const t) ≤ ((f + g) ⊔ const t).shift t := by
  apply add_le_iff'.mpr
  intro a b
  rw [level_shift, level_sup, level_sup, level_sup]
  have ha : (f ⊔ const t) ≤ (f + g) ⊔ const t :=
    sup_le_sup_right (by simpa using add_mono (le_refl f) hg) _
  have hb : (g ⊔ const t) ≤ (f + g) ⊔ const t :=
    sup_le_sup_right (by simpa using add_mono hf (le_refl g)) _
  obtain ia|ia := le_or_gt a t
  · exact inf_le_right.trans ((hb b).trans (((f + g) ⊔ const t).antitone (by linarith)))
  obtain ib|ib := le_or_gt b t
  · exact inf_le_left.trans ((ha a).trans (((f + g) ⊔ const t).antitone (by linarith)))
  rw [level_const, level_const, _root_.ite_eq_right ia.not_ge, _root_.ite_eq_right ib.not_ge,
      sup_bot_eq, sup_bot_eq]
  exact (inf_le_level_add (sub_le_self _ ht)).trans le_sup_left

lemma call_superadd (hf : f.L1) (hg : g.L1) (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) {t : ℝ} (ht : 0 ≤ t) :
    f.call t + g.call t ≤ (f + g).call t := by
  have hf' := hf.sup (.const t)
  have hg' := hg.sup (.const t)
  have hk := (hf.add hg).sup (.const t)
  have e := trace_mono (hf'.add hg') (hk.shift t) (upper_sum_le ht hf0 hg0)
  rw [trace_add hf' hg', trace_shift hk] at e
  unfold call
  linarith


lemma call_compare_box (hf : f.L1) (hf' : f'.L1)
    {b : ℝ} (hb : f ≤ const b) (hb' : f' ≤ const b)
    {a c c' : ℝ}
    (h : ∀ t : ℝ, a < t → t < b → c * size (f.level t) ≤ c' * size (f'.level t)) :
    c * f.call a ≤ c' * f'.call a := by
  obtain hab|hab := le_total a b
  · rw [call_interval hf hb, call_interval hf' hb', ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo hab ((f.integrable_tail ..).const_mul _)
      ((f'.integrable_tail ..).const_mul _) (fun t ht ↦ h t ht.1 ht.2)
  · rw [call_high (hb.trans (const_mono hab)), call_high (hb'.trans (const_mono hab))]
    simp

lemma call_compare_strict (hf : f.Bounded) (hf' : f'.Bounded)
    (h : ∀ t, size (f.strict t) ≤ size (f'.strict t)) (a : ℝ) : f.call a ≤ f'.call a := by
  have h₁ := hf.l1; have h₂ := hf'.l1
  obtain ⟨_,b,_,hb⟩ := hf
  obtain ⟨_,b',_,hb'⟩ := hf'
  rw [← one_mul (f.call a), ← one_mul (f'.call a)]
  apply call_compare_box h₁ h₂ (hb.trans (const_mono (le_max_left b b')))
    (hb'.trans (const_mono (le_max_right ..)))
  intro t _ _
  rw [one_mul, one_mul]
  exact le_of_tendsto_of_tendsto
    ((continuous_size.tendsto _).comp (f.tendsto_strict_left t))
    ((continuous_size.tendsto _).comp (f'.tendsto_strict_left t))
    (.of_forall h)

/-- If nonnegative scores have the same trace and call values are
ordered, the one with lower calls has larger support. -/
lemma support_compare (hf : f.L1) (hf' : f'.L1)
    (hne : 0 ≤ f) (hne' : 0 ≤ f') (he : f.trace = f'.trace)
    (h : ∀ t, f'.call t ≤ f.call t) :
    size (f.strict 0) ≤ size (f'.strict 0) := by
  apply le_of_tendsto_of_tendsto (tendsto_call_right hf 0) (tendsto_call_right hf' 0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [call_low hne, call_low hne', zero_mul, zero_mul, he]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (h t) _) (sub_pos.mpr ht).le

lemma strict_zero_sum (hf : 0 ≤ f) (hg : 0 ≤ g) :
    (f + g).strict 0 = f.strict 0 ⊔ g.strict 0 := by
  apply le_antisymm (strict_add_le_sup (by norm_num))
  have h : f ≤ f + g := by simpa using add_mono (le_refl f) hg
  have k : g ≤ f + g := by simpa using add_mono hf (le_refl g)
  exact sup_le (iSup₂_mono fun t _ ↦ h t) (iSup₂_mono fun t _ ↦ k t)

lemma strict_zero_sum_upper (f g : Score L) (t : ℝ) :
    ((f.shift (-t) ⊔ 0) + (g.shift (-t) ⊔ 0)).strict 0 = (f ⊔ g).strict t := by
  rw [strict_zero_sum le_sup_right le_sup_right]; simp

variable {g' : Score L'}

/-- Compare laws of joins by calls on joins and on sums of upper parts. -/
lemma join_compare (hf : f.Bounded) (hg : g.Bounded)
    (hf' : f'.Bounded) (hg' : g'.Bounded)
    (he : f.law = f'.law) (he' : g.law = g'.law)
    (hs : ∀ a, (f' ⊔ g').call a ≤ (f ⊔ g).call a)
    (hp : ∀ t a, ((f'.shift t ⊔ 0) + (g'.shift t ⊔ 0)).call a ≤
                 ((f.shift t ⊔ 0) + (g.shift t ⊔ 0)).call a) :
    (f ⊔ g).law = (f' ⊔ g').law := by
  have bj := hf.sup hg
  have bj' := hf'.sup hg'
  apply (law_eq_iff_call bj.l1 bj'.l1).mpr
  intro a
  refine le_antisymm (call_compare_strict bj bj' ?_ a) (hs a)
  intro t
  rw [← strict_zero_sum_upper, ← strict_zero_sum_upper]
  have h₁ := (hf.l1.shift (-t)).sup .zero; have h₂ := (hg.l1.shift (-t)).sup .zero
  have h₃ := (hf'.l1.shift (-t)).sup .zero; have h₄ := (hg'.l1.shift (-t)).sup .zero
  refine support_compare (h₁.add h₂) (h₃.add h₄) ?_ ?_ ?_ (hp (-t))
  · simpa only [zero_add] using
      (add_mono (show 0 ≤ f.shift _ ⊔ 0 from le_sup_right) (show 0 ≤ g.shift _ ⊔ 0 from le_sup_right))
  · simpa only [zero_add] using
      (add_mono (show 0 ≤ f'.shift _ ⊔ 0 from le_sup_right) (show 0 ≤ g'.shift _ ⊔ 0 from le_sup_right))
  · rw [trace_add h₁ h₂, trace_add h₃ h₄]
    simp only [trace, zero_eq, law_sup_const, law_shift, he, he']

lemma law_op_eq_iff : f.op.law = f'.op.law ↔ f.law = f'.law := by
  rw [law_op, law_op]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (Measure.map (fun x : ℝ ↦ -x)) h
  simpa [Measure.map_map (by fun_prop : Measurable (fun x : ℝ ↦ -x))
    (by fun_prop : Measurable (fun x : ℝ ↦ -x)), Function.comp_def] using h'

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score
