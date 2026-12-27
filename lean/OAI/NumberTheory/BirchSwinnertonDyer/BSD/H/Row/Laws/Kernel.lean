module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Tail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Reading the limiting law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Real Filter Topology MeasureTheory

/-! ## Payoffs and expansion at long separations -/

namespace BSD.H.Row.Laws

/-- Code values in [−∞,∞) by `x : ℝ` with absolute value `exp z`.
Then `call s x = max (s+z) 0`. -/
def call (s x : ℝ) := log (max 1 (exp s * |x|))

/-- Exponential payoff at length d. -/
def chip (d x : ℝ) := |x| ^ (d⁻¹)

@[simp] lemma exp_call (s x) : exp (call s x) = max 1 (exp s * |x|) :=
  exp_log (by positivity)

lemma call_nonneg (s x) : 0 ≤ call s x := log_nonneg (le_max_left ..)

@[simp] lemma call_zero (s) : call s 0 = 0 := by simp [call]

lemma call_eq (s : ℝ) {x : ℝ} (h : x ≠ 0) : call s x = max (s + log |x|) 0 := by
  apply exp_injective
  rw [exp_call, exp_monotone.map_max, exp_zero, exp_add, exp_log (by positivity), max_comm]

@[fun_prop] lemma continuous_call {X : Type*} [TopologicalSpace X] (s x : X → ℝ)
    (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun t => call (s t) (x t)) := by
  unfold call
  fun_prop (disch := (intros; positivity))

lemma chip_nonneg (d x) : 0 ≤ chip d x := by unfold chip; positivity

variable {d : ℝ}

lemma chip_zero (hd : 0 < d) : chip d 0 = 0 := by
  simp [chip, zero_rpow (inv_pos.mpr hd).ne']

lemma chip_eq (d) {x : ℝ} (h : x ≠ 0) : chip d x = exp (log |x|/d) := by
  rw [chip,rpow_def_of_pos (by positivity),div_eq_mul_inv]

@[fun_prop] lemma continuous_chip (hd : 0 < d) : Continuous (chip d) := by
  unfold chip
  fun_prop (disch := (intros; positivity))

@[simp] lemma chip_one (x) : chip 1 x = |x| := by simp [chip]

lemma chip_exp (d z) : chip d (exp z) = exp (z/d) := by
  rw [chip_eq _ (exp_pos z).ne',abs_of_pos (exp_pos _),log_exp]

/-- Continuous at −∞ too. -/
def coupon (s t x : ℝ) := t * (exp (call s x / t) - 1)

lemma call_le_coupon {t : ℝ} (ht : 0 < t) (s x) : call s x ≤ coupon s t x :=
  (div_le_iff₀' ht).mp (le_sub_iff_add_le.mpr (add_one_le_exp _))

private lemma error {y t : ℝ} (hy : 0 ≤ y) (ht : 2 ≤ t) :
    exp (y/t) - 1 ≤ y/t + (2/t)^2 * exp y := by
  have t0 : 0 < t := by linarith
  have hi : 0 ≤ 1-2/t := by rwa [sub_nonneg, div_le_one t0]
  have hi₂ : exp (y/t) - 1 ≤ (2/t) * exp (y/2) := by
    have e := convexOn_exp.2 (x := y/2) (y := 0) (Set.mem_univ _) (Set.mem_univ _)
      (show 0 ≤ 2/t by positivity) hi (by ring)
    rw [smul_eq_mul, smul_zero,add_zero,show 2/t * (y/2) = y/t by ring, exp_zero,
      smul_eq_mul, smul_eq_mul] at e
    linarith [show 0 ≤ 2/t by positivity]
  have ha := add_one_le_exp (y/t)
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-(y/t))) (exp_pos (y/t)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hb
  have he : exp (y/t) - 1 ≤ y/t + (exp (y/t) - 1)^2 := by
    have hn : 0 ≤ y/t := by positivity
    nlinarith
  refine he.trans (add_le_add le_rfl ((pow_le_pow_left₀ (sub_nonneg.mpr
    (one_le_exp_iff.mpr (by positivity))) hi₂ 2).trans_eq ?_))
  rw [mul_pow,sq (exp _),← exp_add,add_halves]

lemma coupon_le {t : ℝ} (ht : 2 ≤ t) (s x) :
    coupon s t x ≤ call s x + 4/t * (1 + exp s * |x|) := by
  have t0 : 0 < t := by linarith
  have e := error (call_nonneg s x) ht
  rw [exp_call] at e
  calc
    _ ≤ t * (call s x / t + (2/t)^2 * (1 + exp s * |x|)) := by
      apply mul_le_mul_of_nonneg_left (e.trans ?_) t0.le
      gcongr
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
    _ = _ := by field_simp; ring

/-- Expansion also for varying measures, given mass and first moment bounded. -/
theorem coupon_tendsto {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l atTop)
    {μ : ι → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] {B : ℝ}
    (hb : ∀ᶠ i in l, (μ i).real Set.univ ≤ B ∧ Integrable abs (μ i) ∧ ∫ x, |x| ∂μ i ≤ B)
    {s C : ℝ} (hi : ∀ᶠ i in l, Integrable (call s) (μ i))
    (h : Tendsto (fun i => ∫ x, call s x ∂μ i) l (𝓝 C)) :
    Tendsto (fun i => ∫ x, coupon s (t i) x ∂μ i) l (𝓝 C) := by
  have upper := h.add ((tendsto_const_nhds (x := (4:ℝ))).div_atTop ht |>.mul_const (B + exp s * B))
  rw [zero_mul,add_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h upper
  all_goals
    filter_upwards [hb,hi,ht.eventually (eventually_ge_atTop 2)] with i hb hi ht
    have tp : 0 < t i := by linarith
    have bound := hi.add (((integrable_const (1:ℝ)).add (hb.2.1.const_mul (exp s))).const_mul (4/t i))
    have ci : Integrable (coupon s (t i)) (μ i) := by
      refine bound.mono' (by unfold coupon; fun_prop) (.of_forall (fun x => ?_))
      rw [Real.norm_of_nonneg ((call_nonneg s x).trans (call_le_coupon tp s x))]
      exact coupon_le ht s x
  · exact integral_mono hi ci (call_le_coupon tp s)
  · refine (integral_mono ci bound (coupon_le ht s)).trans ?_
    rw [integral_add' hi (((integrable_const (1:ℝ)).add (hb.2.1.const_mul (exp s))).const_mul _),
      integral_const_mul,integral_add' (integrable_const (1:ℝ)) (hb.2.1.const_mul _),
      integral_const,smul_eq_mul,mul_one,integral_const_mul]
    gcongr
    · exact hb.1
    · exact hb.2.2

end BSD.H.Row.Laws

/-! ## Reading positive tails -/

namespace BSD.H.Row.Laws

/-- Law of mass n computing the given curve. -/
structure Reads (μ : Measure ℝ) (n : ℝ) (f : ℝ → ℝ) : Prop where
  mass : μ.real Set.univ = n
  calls (s) : Integrable (call s) μ ∧ (∫ x, call s x ∂μ) = f s

/-- The coded value is at least −s. -/
def tail (s : ℝ) : Set ℝ := {x | x ≠ 0 ∧ 0 ≤ s + log |x|}

@[measurability] lemma measurableSet_tail (s) : MeasurableSet (tail s) := by
  unfold tail
  measurability

private def diff (s h x : ℝ) := (call (s+h) x - call s x)/h

private lemma diff_limit (s x) : Tendsto (fun h => diff s h x) (𝓝[>] 0)
    (𝓝 ((tail s).indicator (fun _ => 1) x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hx : x = 0
  · exact .of_forall fun h => by simp [diff,hx,tail]
  by_cases hi : 0 ≤ s + log |x|
  · rw [Set.indicator_of_mem (show x ∈ tail s from ⟨hx,hi⟩)]
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    rw [diff, call_eq _ hx, call_eq _ hx, max_eq_left hi,
      max_eq_left (by linarith), eq_div_iff hh'.ne']
    ring
  rw [Set.indicator_of_notMem (show x ∉ tail s from fun v => hi v.2)]
  have hn := lt_of_not_ge hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (neg_pos.mpr hn))] with h hh
  rw [diff, call_eq _ hx, call_eq _ hx, max_eq_right hn.le,
    max_eq_right (by linarith),sub_self,zero_div]

namespace Reads

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℝ} {f : ℝ → ℝ}
    (r : Reads μ n f)

include r

lemma slope (s) :
    Tendsto (fun h => (f (s+h)-f s)/h) (𝓝[>] 0) (𝓝 (μ.real (tail s))) := by
  rw [← setIntegral_one_eq_measureReal, ← integral_indicator (measurableSet_tail s)]
  simp_rw [← (r.calls _).2, ← integral_sub (r.calls _).1 (r.calls s).1, ← integral_div]
  refine tendsto_integral_filter_of_dominated_convergence (F := diff s) (fun _ => 1)
    (.of_forall (fun _ => by unfold diff; fun_prop)) ?_ (integrable_const _) (.of_forall (diff_limit s))
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  refine .of_forall fun x => ?_
  rw [diff, norm_div, Real.norm_of_nonneg hh'.le, div_le_one hh', Real.norm_eq_abs, abs_le]
  by_cases hx : x = 0
  · simpa [hx] using hh'.le
  rw [call_eq _ hx, call_eq _ hx]
  grind

omit r in
lemma tail_limit (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun s => μ.real (tail s)) atTop (𝓝 (μ.real {x | x ≠ 0})) := by
  have mono : Monotone tail := fun _ _ h _ v => ⟨v.1,v.2.trans (by gcongr)⟩
  have all : ⋃ s, tail s = {x | x ≠ 0} :=
    Set.Subset.antisymm (Set.iUnion_subset (fun _ _ v => v.1)) fun x hx =>
      Set.mem_iUnion.mpr ⟨-log |x|, hx, by simp⟩
  rw [← all]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop mono)

lemma support {b a : ℝ} (h : ∀ s : ℝ, 0 ≤ s → f s = s*b+a) :
    μ.real {x | x ≠ 0} = b ∧ ∀ᵐ x ∂μ, x ≠ 0 → x ∈ tail 0 := by
  have step (s) (hs : 0 ≤ s) : μ.real (tail s) = b := by
    refine tendsto_nhds_unique (r.slope s) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [eq_div_iff ht'.ne', h s hs, h (s+t) (by positivity)]
    ring
  have full := tendsto_nhds_unique (tail_limit μ)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun s hs => (step s hs).symm))
  refine ⟨full, ?_⟩
  have ae : tail 0 =ᵐ[μ] {x | x ≠ 0} :=
    ae_eq_of_subset_of_measure_ge (fun _ v => v.1)
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (full.trans (step 0 le_rfl).symm).le)
      (measurableSet_tail _).nullMeasurableSet (measure_ne_top _ _)
  exact ae.mono fun _ hx => Eq.mpr hx

/-- On the finite part we have nonnegative values. Expand their mgf. -/
theorem expand {b a : ℝ} (h : ∀ s : ℝ, 0 ≤ s → f s = s*b+a)
    (hi : ∀ t, 0 < t → Integrable (chip t) μ) :
    Tendsto (fun t => t * ((∫ x, chip t x ∂μ) - b)) atTop (𝓝 a) := by
  have hi₁ : Integrable abs μ := (hi 1 zero_lt_one).congr (.of_forall chip_one)
  have ca := (r.calls 0).2
  rw [h 0 le_rfl,zero_mul,zero_add] at ca
  have lim := coupon_tendsto tendsto_id
    (μ := fun _ => μ) (.of_forall fun _ => ⟨le_max_left ..,hi₁,le_max_right ..⟩)
    (.of_forall fun _ => (r.calls 0).1)
    (tendsto_const_nhds.congr (fun _ => ca.symm))
  obtain ⟨mass,sa⟩ := r.support h
  let A : Set ℝ := {x | x ≠ 0}
  have ha : MeasurableSet A := by unfold A; measurability
  refine lim.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  change _ = t * ((∫ x, chip t x ∂μ) - b)
  rw [← mass, ← setIntegral_one_eq_measureReal, ← integral_indicator ha,
    ← integral_sub (hi t ht) ((integrable_const _).indicator ha), ← integral_const_mul]
  refine integral_congr_ae (sa.mono fun x sx => ?_)
  dsimp only [id,coupon]
  by_cases hx : x = 0
  · simp [hx,A,chip_zero ht]
  rw [Set.indicator_of_mem (show x ∈ A from hx), call_eq _ hx, max_eq_left (sx hx).2,
    chip_eq _ hx, zero_add]

end Reads
end BSD.H.Row.Laws

/-! ## Arbitrary-law moments; bounding them via call estimates -/

namespace BSD.H.Row.Laws

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {d n : ℝ} {f : ℝ → ℝ}

lemma Reads.moment (r : Reads μ n f) (hd : 0 < d)
    (hf : Integrable (fun s => kernel d s * f s)) :
    Integrable (chip d) μ ∧
      ∫ x, chip d x ∂μ = ∫ s, kernel d s * f s := by
  have k (x) : ∫ s, kernel d s * call s x = chip d x := by
    by_cases hx : x = 0
    · simp [hx, chip_zero hd]
    rw [chip_eq _ hx, ← kernel_mgf hd]
    simp_rw [call_eq _ hx, sub_neg_eq_add, posPart_def, add_comm _ (log |x|)]
  exact mgf_transfer_of μ call (by unfold Function.uncurry; fun_prop) call_nonneg
    _ k f hf r.calls

/-- Piecewise integral bound. -/
def covering (d : ℝ) (c : ℝ → ℝ) (s : ℝ) :=
  let t := if s ≤ 0 then d/2 else 2*d
  kernel d s * (t * exp (s/t) * c t)

private lemma costs (hd : 0 < d) (c : ℝ → ℝ) : Integrable (covering d c) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  have e (s t : ℝ) :
      kernel d s * (t * exp (s/t) * c t) = exp ((t⁻¹-d⁻¹)*s) * (t*c t / d^2) := by
    rw [show (t⁻¹-d⁻¹)*s = -s/d+s/t by ring, exp_add, kernel]; ring
  have lo : 0 < (d/2)⁻¹-d⁻¹ := sub_pos.mpr ((inv_lt_inv₀ hd (by positivity)).mpr (by linarith))
  have hi : (2*d)⁻¹-d⁻¹ < 0 := sub_neg.mpr ((inv_lt_inv₀ (by positivity) hd).mpr (by linarith))
  apply IntegrableOn.union
  · exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic lo 0).mul_const _)
      (fun s hs => by unfold covering; rw [_root_.ite_eq_left (Set.mem_Iic.mp hs)]; exact (e s _).symm) measurableSet_Iic
  · exact IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi hi 0).mul_const _)
      (fun s hs => by unfold covering; rw [_root_.ite_eq_right (not_le.mpr hs)]; exact (e s _).symm)
      measurableSet_Ioi

lemma bound_moment (hd : 0 < d) (c : ℝ → ℝ) (i : ∀ s, Integrable (call s) μ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 2*d → ∀ s, ∫ x, call s x ∂μ ≤ t * exp (s/t) * c t) :
    Integrable (chip d) μ ∧ (∫ x, chip d x ∂μ) ≤ ∫ s, covering d c s := by
  let f s := ∫ x, call s x ∂μ
  have r : Reads μ _ f := ⟨rfl,fun s => ⟨i s,rfl⟩⟩
  have le (s) : kernel d s * f s ≤ covering d c s := by
    unfold covering
    dsimp only
    apply mul_le_mul_of_nonneg_left _ (kernel_nonneg ..)
    exact h _ (by split <;> positivity) (by split <;> linarith) s
  have hf : Integrable (fun s => kernel d s * f s) := by
    have fc : Continuous (Function.uncurry call) := by unfold Function.uncurry; fun_prop
    refine (costs hd c).mono' ((continuous_kernel d).stronglyMeasurable.mul
      fc.stronglyMeasurable.integral_prod_right).aestronglyMeasurable (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (kernel_nonneg ..) (integral_nonneg (call_nonneg s)))]
    exact le s
  obtain ⟨i,e⟩ := r.moment hd hf
  exact ⟨i,e.trans_le (integral_mono hf (costs hd c) le)⟩

/-! ## Merging in the identity -/

private def floorAtZero (x : ℝ) := exp (call 0 x)

@[fun_prop] private lemma meas : Measurable floorAtZero := by unfold floorAtZero; fun_prop

private lemma floor_call (s x : ℝ) :
    call s (floorAtZero x) = max s 0 + call (min s 0) x := by
  rw [floorAtZero,call_eq _ (by positivity),abs_of_nonneg (by positivity), log_exp]
  by_cases hx : x = 0
  · simp [hx]
  rw [call_eq _ hx,call_eq _ hx]
  grind

lemma Reads.merge (r : Reads μ n f) {g : ℝ → ℝ}
    (eq : ∀ s, g s = max s 0 * n + f (min s 0))
    (hd : 0 < d) (hf : Integrable (fun s => kernel d s * f s))
    (hg : Integrable (fun s => kernel d s * g s)) :
    (∫ s, kernel d s * f s) ≤ ∫ s, kernel d s * g s := by
  have q : Reads (μ.map floorAtZero) n g := by
    have ic (s) : AEStronglyMeasurable (call s) (μ.map floorAtZero) := by fun_prop
    refine ⟨?_,fun s => ⟨?_,?_⟩⟩
    · rw [measureReal_def,Measure.map_apply meas MeasurableSet.univ]
      exact r.mass
    · apply (integrable_map_measure (ic s) meas.aemeasurable).mpr
      exact ((integrable_const _).add (r.calls _).1).congr (.of_forall fun _ => (floor_call ..).symm)
    · rw [integral_map meas.aemeasurable (ic s)]
      simp_rw [floor_call]
      rw [integral_add (integrable_const _) (r.calls _).1,
        (r.calls _).2,integral_const,smul_eq_mul,r.mass,mul_comm,eq]
  obtain ⟨i,k⟩ := r.moment hd hf
  obtain ⟨j,l⟩ := q.moment hd hg
  rw [← k,← l,integral_map meas.aemeasurable j.aestronglyMeasurable]
  refine integral_mono i ((integrable_map_measure j.aestronglyMeasurable meas.aemeasurable).mp j)
    (fun x => ?_)
  change chip d x ≤ chip d (floorAtZero x)
  rw [chip,chip,floorAtZero,abs_of_nonneg (by positivity : 0 ≤ exp _),exp_call,
    exp_zero,one_mul]
  gcongr
  exact le_max_right ..

end BSD.H.Row.Laws

end OAI.NumberTheory.BirchSwinnertonDyer
