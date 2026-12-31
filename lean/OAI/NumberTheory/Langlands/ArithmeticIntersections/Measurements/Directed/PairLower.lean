module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairUpper
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PairTest.PairBoost
import OAI.Probability.Langlands.Thermal

/-!
# Lower pair formula for relaxed tests

Extract a tail at rate q contributing the desired thermal value (finite
mesh, moment convergence, power law). Then use finite-stage row-column
amplification at the rank scales given by q.

This yields, just like the manuscript, a relaxed test that makes the
vertical gain visible with positive rank fraction. A difference: the
rate q is net. In detail, if a,b are log ranks per stage of the two
ports, the shared labels have rate a+b−2q, while the right gate's
rank ratio has rate a+b−q.
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open _root_.MeasureTheory Filter
open scoped Ac NNReal Topology

variable {C : Ac.{0}} [Tensor C]

open Dress

variable {k : Kit C} {s : Scroll C} {A B : C}

open Real

variable {I : Type} {t : Timer I} {o : Observation I C} {p : I → Shape}
variable {c e : ℝ≥0} {f : Mor A B}

namespace PairTest

open Probability.Langlands

section

variable {X Y : I → C} {F : Arr X Y} {a b : ℝ}

private def HasTail (t : Timer I) (o : Observation I C) (c e : ℝ≥0) (F : Arr X Y) (u q : ℝ) : Prop :=
  ∀ᶠ j in o.fl,
    let i := o.proj j
    exp (t.N i * q) ≤
      tail ((o.read j).law (.leaf (X i) c) (.leaf (Y i) e) (F i)) (t.N i * u)

/-- Squeeze the right rate; convert a label bound to slack. -/
private theorem rateSlack (t : Timer I) {β ε : ℝ} {r l : I → ℝ}
    (hr : ∀ i, r i ∈ Set.Icc (exp (t.N i * β)) (2 * exp (t.N i * β)))
    (hl : ∀ i, l i ≤ 16 * exp (t.N i * ε)) :
    Tendsto (fun i => Real.log (r i) / t.N i) t.fl (𝓝 β) ∧
      ∀ η, ε < η → ∀ᶠ i in t.fl, l i ≤ exp (t.N i * η) := by
  have top : Tendsto t.N t.fl atTop := tendsto_natCast_atTop_atTop.comp t.top
  have pos (i) : 0 < t.N i := by exact_mod_cast t.pos i
  constructor
  · have lim : Tendsto (fun i => Real.log 2 / t.N i + β) t.fl (𝓝 β) := by
      simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop top).add_const β
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    · intro i
      rw [le_div_iff₀' (pos i), le_log_iff_exp_le ((exp_pos _).trans_le (hr i).1)]
      exact (hr i).1
    · intro i
      have := Real.log_le_log ((exp_pos _).trans_le (hr i).1) (hr i).2
      rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp] at this
      rw [div_le_iff₀ (pos i), add_mul, div_mul_cancel₀ _ (pos i).ne', mul_comm β]
      exact this
  · intro η hη
    have tend := tendsto_exp_atTop.comp (top.atTop_mul_const' (sub_pos.mpr hη))
    filter_upwards [tend.eventually (eventually_ge_atTop 16)] with i hi
    refine (hl i).trans ((mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_)
    rw [Function.comp_apply, ← exp_add, mul_sub, sub_add_cancel]

variable (ho : o.Law t k) (hx : ∀ i, k.good (X i)) (hy : ∀ i, k.good (Y i))
    (ea : ∀ i, k.rank (X i) = exp (t.N i * a))
    (eb : ∀ i, k.rank (Y i) = exp (t.N i * b)) {u q : ℝ}
    (ht : HasTail t o c e F u q)
include ho hx hy ea eb ht

private theorem tail_rate : q ≤ a ∧ q ≤ b := by
  unfold HasTail at ht
  obtain ⟨j,hj⟩ := ht.exists
  let i := o.proj j
  have ax := valid_leaf (hx i) c
  have ay := valid_leaf (hy i) e
  have := (ho.reads j).finite ax ay (F i)
  have ht' := hj.trans (measureReal_mono (Set.subset_univ _))
  have hn : 0 < t.N i := by exact_mod_cast t.pos i
  constructor
  · exact (mul_le_mul_iff_right₀ hn).mp (exp_le_exp.mp
      ((ht'.trans ((ho.reads j).mass_src ax ay (F i))).trans_eq (ea i)))
  · exact (mul_le_mul_iff_right₀ hn).mp (exp_le_exp.mp
      ((ht'.trans ((ho.reads j).mass_tgt ax ay (F i))).trans_eq (eb i)))

private theorem of_tail {d z : ℝ} (hz : z < u + d*q) :
    ∃ T v β ε, 0 ≤ ε ∧ RelaxBound t k T β ε ∧ Gain t k o c e F T v ∧
      z < v + d * (β - ε) := by
  obtain ⟨hqa,hqb⟩ := tail_rate ho hx hy ea eb ht
  have pos (i) : 0 < t.N i := by exact_mod_cast t.pos i
  choose T good ratio right card hit using fun i =>
    amplify (hx i) (hy i) (exp_pos (t.N i * q)) (ea i) (eb i)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqa (pos i).le))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqb (pos i).le))
  obtain ⟨v,hzv,hvu⟩ := exists_between (show z - d*q < u from by linarith)
  refine ⟨T,v,a-q+b,a-q+(b-q), by linarith, ?_, ?_, by linarith⟩
  · simp only [← exp_sub, ← exp_add, ← mul_sub, ← mul_add] at right card
    obtain ⟨rate,slack⟩ := rateSlack t right card
    exact ⟨.of_forall good, ⟨_,_, by norm_num, .of_forall ratio⟩, rate, slack⟩
  · refine ⟨(u-v)/8, by linarith, ?_⟩
    unfold HasTail at ht
    filter_upwards [ht] with j hj
    let i := o.proj j
    have hi := hit i _ (ho.reads j) _ _ _ _ hj
    have hle := mul_le_mul_of_nonneg_left hvu.le (pos i).le
    refine le_trans ?_ (((good i).capped (ho.reads j) _ _ _).tail_call hle)
    calc
      _ = ((T i).source k / 8) * (t.N i * u - t.N i * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr hi)
        (sub_nonneg.mpr hle)

end

section

variable (ho : o.Law t k) (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : k.good A) (hb : k.good B)
    {a : ℝ} (ea : ∀ i, k.rank (powers p A i) = exp (t.N i * a))

include ho hp ha hb ea

private theorem tail_pos {z d : ℝ} (hd : 0 < d)
    (hz : ↑z < thermal (o.base.law (.leaf A c) (.leaf B e) f) d) :
    ∃ u q : ℝ, z < u + d*q ∧ HasTail t o c e (powersMap p f) u q := by
  obtain ⟨y,hzy,hy⟩ := exists_between hz
  lift y to ℝ using (bot_le.trans_lt hzy).ne'
  have ax := valid_leaf ha c
  have ay := valid_leaf hb e
  obtain ⟨w,hw⟩ := Scroll.common_cap ax ay f
  let μ := fun j => (o.read j).power (p (o.proj j)) c e f
  have top : Tendsto t.N t.fl atTop := tendsto_natCast_atTop_atTop.comp t.top
  refine extract_tail (μ := μ) (c := w) (a := a) (top.comp ho.tendsto) hd
    (WithBot.coe_lt_coe.mp hzy) (fun j => (ho.reads j).power_capped ha hb ..) ?_ ?_ ?_
  · intro j
    have := (ho.reads j).power_cap ha hb (p (o.proj j)) (hw _ (ho.reads j))
    rw [hp] at this
    exact this
  · intro j
    exact ((ho.reads j).mass_src (valid_leaf (ha.pow _) c) (valid_leaf (hb.pow _) e) _).trans_eq
      (ea (o.proj j))
  · filter_upwards [(ho.moment ax ay f hd).eventually
      (lt_mem_nhds ((lt_thermal_pos hd).mp hy))] with j hj
    dsimp only [μ]
    rw [(ho.reads j).power_moment ha hb, hp, mul_div_assoc, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (le_of_lt hj) _

variable {b : ℝ} (eb : ∀ i, k.rank (powers p B i) = exp (t.N i * b))

include eb

private theorem tail_zero {z : ℝ}
    (hz : ↑z < thermal (o.base.law (.leaf A c) (.leaf B e) f) 0) :
    ∃ u q : ℝ, z < u ∧ HasTail t o c e (powersMap p f) u q := by
  obtain ⟨y,hzy,hy⟩ := exists_between hz
  lift y to ℝ using (bot_le.trans_lt hzy).ne'
  have cap := ho.base.capped (valid_leaf ha c) (valid_leaf hb e) f
  have h1 := cap.lt_thermal_zero.mp hy
  have h2 : 0 * a < y - z := by linarith [WithBot.coe_lt_coe.mp hzy]
  have ev := (continuousWithinAt_id (x := (0:ℝ)) (s := Set.Ioi 0))
  obtain ⟨d, hd1, hd2, hd⟩ := ((ev.eventually (gt_mem_nhds h1)).and
    (((ev.mul continuousWithinAt_const).eventually (gt_mem_nhds h2)).and
      self_mem_nhdsWithin)).exists
  change 0 < d at hd
  change d*a < y-z at hd2
  obtain ⟨u,q,hz',ht⟩ :=
    tail_pos ho hp ha hb ea hd (cap.lt_pos_of_lt_zero hd hd1)
  have hq := (tail_rate ho (fun _ => ha.pow _) (fun _ => hb.pow _) ea eb ht).1
  exact ⟨u,q, by linarith [mul_le_mul_of_nonneg_left hq hd.le],ht⟩

end

public theorem mass_pos {μ : Measure ℝ} (cap : Capped μ) {z d : ℝ} (hd : 0 ≤ d)
    (hz : ↑z < thermal μ d) : 0 < μ.real Set.univ := by
  by_contra! hn
  have eq := hn.antisymm measureReal_nonneg
  have := cap.finite
  simp [measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] at eq
  subst μ
  rcases hd.eq_or_lt with rfl|hd
  · simpa [callPayoff] using cap.lt_thermal_zero.mp hz
  · have := (lt_thermal_pos hd).mp hz
    simp [thermalZ] at this
    exact (exp_pos _).not_gt this

public theorem rank_eq (hp : ∀ i, Fintype.card (p i).pos = t.n i)
    (ha : 0 < k.rank A) (i) :
    k.rank (powers p A i) = exp (t.N i * Real.log (k.rank A)) := by
  rw [powers, k.rank_pow, hp, exp_nat_mul, exp_log ha]

end PairTest

open PairTest

public theorem rowPriceTheorem : RowPriceTheorem := by
  intro C _ I t k o ho p hp c e A B ha hb f d hd
  refine ⟨fun test gain => upper ho hp ha hb hd test gain, fun z hz => ?_⟩
  have ax := valid_leaf ha c
  have ay := valid_leaf hb e
  have m := mass_pos (ho.base.capped ax ay f) hd hz
  have pa : 0 < k.rank A := m.trans_le (ho.base.mass_src ax ay f)
  have pb : 0 < k.rank B := m.trans_le (ho.base.mass_tgt ax ay f)
  have ea := rank_eq hp pa
  have eb := rank_eq hp pb
  obtain ⟨u,q,hz',ht⟩ : ∃ u q, z < u + d*q ∧ HasTail t o c e (powersMap p f) u q := by
    rcases hd.eq_or_lt with rfl|hd
    · simpa only [zero_mul, add_zero] using tail_zero ho hp ha hb ea eb hz
    · exact tail_pos ho hp ha hb ea hd hz
  exact of_tail ho (fun _ => ha.pow _) (fun _ => hb.pow _) ea eb ht hz'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
