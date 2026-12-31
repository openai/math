module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Diamond
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Words
public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment.Layer
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.SeasonProof
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Measures
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# One-sided moment bounds and comparison principle

Via the layer integral, M (integral moment) is tensor submultiplicative
and obeys stack and cover estimates. Via type tests, m (sup moment)
is bounded after comparison. Effective logarithmic gap between them.
A rank squeezed between them thus achieves both root limits.

MS: price:trims:moment, price:trims:comparison.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment

open scoped Ac
open Set MeasureTheory Filter Topology

variable {C : Ac.{0}} [Tensor C] {X Y Z W : C}
open Real

variable (r : Rank C) (f : Mor X Y) {p a : ℝ}

lemma tail_nn (ha : 0 ≤ a) : 0 ≤ tail r f a := (tail_rank r ha).nn f

lemma M_nn (p) : 0 ≤ M r p f :=
  integral_nonneg fun x => rpow_nonneg x.2.1 p

lemma M_one : M r 1 f = (r.val f : ℝ) := by
  simp only [M, Real.rpow_one, law_mean]

lemma tail_cap (ha : a ∈ Icc (0 : ℝ) 1) :
    tail r f a ≤ (r.val f : ℝ) * (1 - a) := by
  rw [law_hinge _ _ ha.1, ← law_mean, ← integral_mul_const]
  apply integral_mono (integrable (by fun_prop)) (integrable (by fun_prop))
  intro x
  refine max_le ?_ (mul_nonneg x.2.1 (sub_nonneg.mpr ha.2))
  dsimp
  rw [mul_sub, mul_one]
  exact sub_le_sub_left (mul_le_of_le_one_left ha.1 x.2.2) _

lemma tail_le (ha : a ∈ Icc (0 : ℝ) 1) : tail r f a ≤ (r.val f : ℝ) :=
  (tail_cap r f ha).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ ha.1))

lemma m_greatest (hp : 1 ≤ p) :
    IsGreatest ((fun a => a ^ (p - 1) * tail r f a) '' Icc (0 : ℝ) 1) (m r p f) := by
  let g (a : ℝ) := a ^ (p - 1) * tail r f a
  have c : Continuous g :=
    (continuous_id'.rpow_const (fun _ => .inr (sub_nonneg.mpr hp))).mul (tail_cont r f)
  have k := (isCompact_Icc.image c).isGreatest_sSup ((nonempty_Icc.mpr zero_le_one).image g)
  have lub : IsLUB (g '' Ioc 0 1) (sSup (g '' Icc 0 1)) := by
    refine ⟨fun a ha => k.2 (image_mono Ioc_subset_Icc_self ha), ?_⟩
    intro b hb
    have h : Icc 0 1 ⊆ {a | g a ≤ b} := by
      rw [← closure_Ioc zero_ne_one]
      exact closure_minimal (fun a ha => hb ⟨a, ha, rfl⟩) (isClosed_le c continuous_const)
    apply k.isLUB.2
    rintro _ ⟨a, ha, rfl⟩
    exact h ha
  have e : m r p f = _ := lub.csSup_eq ((nonempty_Ioc.mpr zero_lt_one).image g)
  rw [e]
  exact k

lemma le_m (hp : 1 ≤ p) (ha : a ∈ Icc (0 : ℝ) 1) :
    a ^ (p - 1) * tail r f a ≤ m r p f :=
  (m_greatest r f hp).2 ⟨a, ha, rfl⟩

lemma m_nn (hp : 1 ≤ p) : 0 ≤ m r p f :=
  (mul_nonneg (rpow_nonneg zero_le_one _) (tail_nn r f zero_le_one)).trans
    (le_m r f hp ⟨zero_le_one, le_rfl⟩)

lemma m_pos (hp : 1 ≤ p) (h : 0 < (r.val f : ℝ)) : 0 < m r p f := by
  have near : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Ioc (0 : ℝ) 1 ∧ 0 < tail r f a := by
    have h0 : 0 < tail r f 0 := by rwa [tail_zero]
    exact (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      ((tail_cont r f).continuousAt.continuousWithinAt.eventually (lt_mem_nhds h0))
  obtain ⟨a, ha, ht⟩ := near.exists
  exact (mul_pos (rpow_pos_of_pos ha.1 _) ht).trans_le (le_m r f hp ⟨ha.1.le, ha.2⟩)

lemma m_one : m r 1 f = (r.val f : ℝ) := by
  obtain ⟨a, ha, e⟩ := (m_greatest r f le_rfl).1
  simp only [sub_self, rpow_zero, one_mul] at e
  refine le_antisymm (e.ge.trans (tail_le r f ha)) ?_
  have h := le_m r f le_rfl (left_mem_Icc.mpr zero_le_one)
  rw [sub_self, rpow_zero, one_mul, tail_zero] at h
  exact h

lemma m_mul_le (g : Mor Z W) (hp : 1 ≤ p) :
    m r p f * m r p g ≤ m r p (f ⊗ₐ g) := by
  obtain ⟨a, ha, e⟩ := (m_greatest r f hp).1
  obtain ⟨b, hb, d⟩ := (m_greatest r g hp).1
  have hab : a * b ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩
  apply le_trans _ (le_m r _ hp hab)
  rw [← e, ← d, mul_mul_mul_comm, ← mul_rpow ha.1 hb.1]
  exact mul_le_mul_of_nonneg_left ((season C).lower r f g ha.1 hb.1) (rpow_nonneg hab.1 _)

lemma M_le (hp : 1 ≤ p) : M r p f ≤ (r.val f : ℝ) := by
  rw [← law_mean]
  have c : Continuous (fun x : unitInterval => (x : ℝ) ^ p) :=
    continuous_subtype_val.rpow_const (fun _ => .inr (by linarith))
  apply integral_mono (integrable c) (integrable continuous_subtype_val)
  exact fun x => rpow_le_self_of_le_one x.2.1 x.2.2 hp

lemma M_mean (hp : 1 ≤ p) :
    (r.val f : ℝ) ≤ (r.dim X : ℝ) ^ (1 - p⁻¹) * M r p f ^ p⁻¹ := by
  rcases hp.eq_or_lt with rfl | hp
  · simp [M_one]
  have pq := HolderConjugate.conjExponent hp
  have e : p.conjExponent⁻¹ = 1 - p⁻¹ := by
    linarith only [(holderConjugate_iff.mp pq).2]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg pq.symm (μ := law r f)
    (f := fun _ => (1 : ℝ)) (g := fun x => (x : ℝ)) (Eventually.of_forall fun _ => zero_le_one)
    (Eventually.of_forall fun x => x.2.1) (memLp_const _)
    (MemLp.of_bound continuous_subtype_val.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg x.2.1]; exact x.2.2))
  simp only [one_mul, one_rpow, law_mean, integral_const, law_mass, smul_eq_mul, mul_one, one_div, e] at h
  exact h

lemma M_layer (hp : 1 < p) : M r p f = layer p (tail r f) := by
  unfold M
  rw [← layer_hinges _ hp continuous_subtype_val (fun b => b.2)]
  exact layer_congr p (fun _ ha => (law_hinge r f ha).symm)

/-- Weighted tail formula. -/
lemma M_integral (hp : 1 < p) :
    IntervalIntegrable (fun a => a ^ (p - 2) * tail r f a) volume 0 1 ∧
    M r p f = p * (p - 1)* ∫ a in (0 : ℝ)..1, a ^ (p - 2) * tail r f a := by
  rw [M_layer r f hp]
  exact layer_eq hp (tail_cont r f)

lemma M_le_mul (g : Mor Z W) (hp : 1 ≤ p) :
    M r p (f ⊗ₐ g) ≤ M r p f * M r p g := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [M_one, M_one, M_one, r.mul, NNReal.coe_mul]
  let μ := (law r f).prod (law r g)
  let x (z : unitInterval × unitInterval) := (z.1 : ℝ) * (z.2 : ℝ)
  have c : Continuous x := by unfold x; fun_prop
  have hx (z) : x z ∈ Icc (0 : ℝ) 1 := (z.1 * z.2).2
  calc
    _ ≤ layer p (hinges μ x) := by
      rw [M_layer _ _ hp]
      apply layer_mono hp (tail_cont ..) (hinges_cont _ c)
      intro a ha
      have h : Continuous (fun z => max (x z - a) 0) :=
        (c.sub continuous_const).max continuous_const
      unfold hinges μ
      rw [integral_prod _ (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      exact (season C).upper r f g ha
    _ = _ := by
      rw [layer_hinges _ hp c hx]
      unfold M
      rw [← integral_prod_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => mul_rpow z.1.2.1 z.2.2.1

lemma M_diamond (hp : 1 ≤ p) : Diamond (M r p) := by
  rcases hp.eq_or_lt with rfl | hp
  · convert diamond r using 1
    ext
    exact M_one ..
  constructor
  · intro X Y
    exact le_antisymm ((M_le _ _ hp.le).trans_eq (cost_zero ..)) (M_nn ..)
  · intro _ _ _ _ _ _ f g t x y k l eq
    simp only [M_layer _ _ hp]
    rw [← layer_add hp (tail_cont ..) (tail_cont ..), ← layer_add hp (tail_cont ..) (tail_cont ..)]
    exact layer_mono hp ((tail_cont ..).add (tail_cont ..)) ((tail_cont ..).add (tail_cont ..))
      (fun _ ha => (diamond_tail r ha).cost f g t x y k l eq)

private lemma tangent {d v c t : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hv : 0 ≤ v)
    (h : a * d + t ≤ d ^ (1 - p⁻¹) * v ^ p⁻¹) (k : v ≤ a ^ p * d + c) :
    p * (a ^ (p - 1) * t) ≤ c := by
  have pp : 0 < p := by linarith
  have e : p * (1 - p⁻¹) = p - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ pp.ne']
  have pow : a ^ (p - 1) * a = a ^ p := by
    simpa using (Real.rpow_add_of_nonneg ha (sub_nonneg.mpr hp) zero_le_one).symm
  have ag : a ^ p * d + a ^ (p - 1) * t ≤ (1 - p⁻¹) * (a ^ p * d) + p⁻¹ * (a ^ p * d + c) :=
    calc
      _ = a ^ (p - 1) * (a * d + t) := by rw [mul_add, ← mul_assoc _ a, pow]
      _ ≤ a ^ (p - 1) * (d ^ (1 - p⁻¹) * v ^ p⁻¹) :=
        mul_le_mul_of_nonneg_left h (rpow_nonneg ha _)
      _ = (a ^ p * d) ^ (1 - p⁻¹) * v ^ p⁻¹ := by
        rw [Real.mul_rpow (rpow_nonneg ha _) hd, ← Real.rpow_mul ha, e, mul_assoc]
      _ ≤ (1 - p⁻¹) * (a ^ p * d) + p⁻¹ * v :=
        Real.geom_mean_le_arith_mean2_weighted (right_cut hp).1 (by positivity)
          (by positivity) hv (sub_add_cancel ..)
      _ ≤ _ := by gcongr
  rw [← mul_inv_cancel_left₀ pp.ne' c]
  exact mul_le_mul_of_nonneg_left (by linarith only [ag]) pp.le

/-- Type comparison. -/
lemma comparison {c : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (T : Tests r f p c) :
    p * m r p f ≤ c := by
  obtain ⟨a, ha, e⟩ := (m_greatest r f hp).1
  rw [← e]
  exact tangent hp ha.1 (by positivity)
    (add_nonneg (mul_nonneg (rpow_nonneg ha.1 _) (by positivity)) hc)
    (T.bound r f hp hc ha.1) le_rfl

lemma sandwich (hp : 1 ≤ p) :
    p * m r p f ≤ M r p f := by
  apply comparison _ _ hp (M_nn ..)
  have d := M_diamond r hp
  let e : Trim.Quote C := ⟨fun g => ⟨_, d.nn g⟩⟩
  apply cheap_tests _ _ hp (e := e)
  · exact .soft ⟨fun _ => M_le _ _ hp, d.lift_le, d.desc_le,
      fun _ _ => M_le_mul _ _ _ hp⟩
  · intro X Y g
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
    exact M_mean _ g hp

/-- Converting the logarithmic gap to a bound on the gap of roots. -/
private lemma gap_rt {n : ℕ} (hn : 0 < n) {A N U : ℝ}
    (ha : 0 ≤ A) (nz : 0 ≤ N) (uz : 0 ≤ U) (na : N ≤ A ^ n)
    (gap : U ≤ N * (1 - 2 * log (N / A ^ n))) :
    rt n U - rt n N ≤ A * error n := by
  have nr : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  let y := rt n (N / A ^ n)
  have y0 : 0 ≤ y := rpow_nonneg (by positivity) _
  have y1 : y ≤ 1 :=
    rpow_le_one (by positivity) (div_le_one_of_le₀ na (by positivity)) (by positivity)
  have yr : A * y = rt n N := by
    calc
      _ = rt n (A ^ n) * y := by rw [rt_pow ha hn]
      _ = _ := by
        unfold y
        rw [← rt_mul (by positivity) (by positivity)]
        by_cases h : A ^ n = 0
        · rw [h, zero_mul, le_antisymm (na.trans_eq h) nz]
        · rw [mul_div_cancel₀ _ h]
  have lg : y * -log y ≤ 1 / exp 1 := by
    rcases y0.eq_or_lt with h | h
    · rw [← h, zero_mul]; positivity
    rw [mul_comm, ← le_div_iff₀ h]
    have t := log_le_sub_one_of_pos (show 0 < 1 / exp 1 / y by positivity)
    rw [log_div (by positivity) h.ne', log_div one_ne_zero (by positivity), log_one, log_exp] at t
    linarith only [t]
  have L0 : 0 ≤ -log y := neg_nonneg.mpr (log_nonpos y0 y1)
  let b := 1 + 2 * n * (-log y)
  have b0 : 0 ≤ b := by unfold b; positivity
  have ub : U ≤ N * b := by
    have e : y ^ n = N / A ^ n := rpow_inv_natCast_pow (by positivity) hn.ne'
    rw [← e, log_pow] at gap
    exact gap.trans_eq (by unfold b; ring)
  calc
    _ ≤ rt n (N * b) - rt n N := sub_le_sub_right (rt_le uz ub) _
    _ = A * ((1 - y + y * rt n b) - 1) := by rw [rt_mul nz b0, ← yr]; ring
    _ ≤ _ := by
      unfold error
      refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ha
      calc
        _ ≤ rt n (1 - y + y * b) := by
          have c : ConcaveOn ℝ (Ici 0) (rt n) :=
            concaveOn_rpow (by positivity) (inv_le_one_of_one_le₀ nr)
          have t := c.2 (mem_Ici.mpr zero_le_one) (mem_Ici.mpr b0) (sub_nonneg.mpr y1) y0
            (sub_add_cancel 1 y)
          rw [show rt n 1 = 1 from Real.one_rpow _] at t
          simpa only [smul_eq_mul, mul_one] using t
        _ ≤ _ := by
          apply rt_le (add_nonneg (sub_nonneg.mpr y1) (mul_nonneg y0 b0))
          unfold b
          rw [div_eq_mul_inv] at lg ⊢
          linarith only [mul_le_mul_of_nonneg_left lg (show 0 ≤ 2 * (n : ℝ) by positivity)]

lemma gap (hp : 1 ≤ p) (na : p * m r p f ≤ (r.val f : ℝ)) :
    M r p f ≤ p * m r p f * (1 - 2 * log (p * m r p f / (r.val f : ℝ))) := by
  have pp : 0 < p := by linarith
  rcases (show 0 ≤ (r.val f : ℝ) by positivity).eq_or_lt with h | h
  · have e := le_antisymm (na.trans_eq h.symm) (mul_nonneg pp.le (m_nn r f hp))
    rw [e, zero_mul]
    exact (M_le r f hp).trans_eq h.symm
  rcases hp.eq_or_lt with rfl | hp
  · rw [M_one, m_one, one_mul, div_self h.ne', log_one, mul_zero, sub_zero, mul_one]
  rw [M_layer _ _ hp]
  exact layer_gap hp (tail_cont ..) (mul_pos pp (m_pos r f hp.le h)) na
    (fun _ ha => tail_cap r f ha)
    (fun _ ha => mul_le_mul_of_nonneg_left (le_m r f hp.le ha) pp.le)

lemma rate (hp : 1 ≤ p) (n) (hn : 0 < n) :
    rt n (M r p (powArr f n)) - rt n (p * m r p (powArr f n)) ≤ (r.val f : ℝ) * error n := by
  have na := (sandwich r (powArr f n) hp).trans (M_le _ _ hp)
  apply gap_rt hn (by positivity)
    (mul_nonneg (by linarith) (m_nn _ _ hp)) (M_nn ..)
  · rwa [← cost_pow]
  · rw [← cost_pow]
    exact gap _ _ hp na

theorem roots_of_bounds (hp : 1 ≤ p) (s : Rank C)
    (lo : ∀ {X Y} (g : Mor X Y), p * m r p g ≤ (s.val g : ℝ))
    (hi : ∀ {X Y} (g : Mor X Y), (s.val g : ℝ) ≤ M r p g) :
    Roots p (r.val f) (s.val f) (fun n => M r p (powArr f n)) (fun n => m r p (powArr f n)) := by
  have nn {A B : C} (g : Mor A B) : 0 ≤ p * m r p g :=
    mul_nonneg (by linarith) (m_nn r g hp)
  apply roots_of_gap hp (fun _ => m_nn r _ hp)
  · intro n hn
    have e : rt n (s.val (powArr f n)) = s.val f := by
      rw [cost_pow, rt_pow (by positivity) hn]
    rw [← e]
    exact ⟨rt_le (nn _) (lo _), rt_le (by positivity) (hi _)⟩
  · exact rate r f hp

/-! Integrability side conditions for measures, tails, and moments. -/

lemma law_integrable (a b : ℝ) :
    Integrable (fun x : unitInterval => (x : ℝ)) (law r f) ∧
    Integrable (fun x : unitInterval => max ((x : ℝ) - a) 0) (law r f) ∧
    Integrable (fun x : unitInterval => max a (b * (x : ℝ))) (law r f) ∧
    ∀ p : ℝ, 1 ≤ p → Integrable (fun x : unitInterval => (x : ℝ) ^ p) (law r f) :=
  ⟨integrable (by fun_prop), integrable (by fun_prop), integrable (by fun_prop),
    fun p _ => integrable (continuous_subtype_val.rpow_const (fun _ => .inr (by linarith)))⟩

lemma law_scalar_measurable (c : unitInterval) : Measurable (fun x => c * x) :=
  (continuous_const.mul continuous_id').measurable

lemma upper_integrable (g : Mor Z W) (a : ℝ) :
    (∀ x : unitInterval, Integrable (fun y : unitInterval => max ((x : ℝ) * (y : ℝ) - a) 0)
      (law r g)) ∧
    Integrable (fun x : unitInterval => ∫ y : unitInterval,
      max ((x : ℝ) * (y : ℝ) - a) 0 ∂(law r g)) (law r f) := by
  refine ⟨fun x => integrable (by fun_prop), integrable ?_⟩
  rw [← Measure.restrict_univ (μ:=law r g)]
  refine continuous_parametric_integral_of_continuous ?_ isCompact_univ
  unfold Function.uncurry
  fun_prop

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Moment
