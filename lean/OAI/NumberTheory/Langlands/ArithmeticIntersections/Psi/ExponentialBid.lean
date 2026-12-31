module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Quantile
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exponential pricing

To bid for the exponential slope charge of a discrete random variable
we use the dual formula with intercepts. Splitting off the highest layer
and using the exponential stop-loss formula gives a bid up to the
quantile price, even in the presence of probability-zero outcomes.

Independent of comparison.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi

open MeasureTheory Filter

lemma integral_exp_moment (n : ℕ) :
    ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ n = (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (n : ℝ) + 1 by positivity) zero_lt_one
  simpa [mul_comm,Real.Gamma_nat_eq_factorial] using h

lemma integral_exp_first :
    ∫ t in Set.Ioi 0, Real.exp (-t) * t = 1 := by
  simpa using integral_exp_moment 1

lemma integrable_exp_moment (n : ℕ) :
    IntegrableOn (fun t => Real.exp (-t) * t ^ n) (Set.Ioi 0) := by
  by_contra h
  have k := integral_undef h
  rw [integral_exp_moment] at k
  exact (Nat.cast_ne_zero.mpr n.factorial_ne_zero) k

lemma integrable_exp_first :
    IntegrableOn (fun t => Real.exp (-t) * t) (Set.Ioi 0) := by
  simpa using integrable_exp_moment 1

lemma stop_loss {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Set.Ioi 0, Real.exp (-t) * (t-c)⁺ = Real.exp (-c) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ c]
  calc
    _ = ∫ t in Set.Ioi 0, Real.exp (-c) * (Real.exp (-t) * t) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae; filter_upwards with t
      rcases le_or_gt t 0 with h|h
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from h.not_gt),
          Set.indicator]
        split
        · rw [add_sub_cancel_right,posPart_of_nonpos h,mul_zero]
        · rfl
      rw [Set.indicator_of_mem (show t+c ∈ Set.Ioi 0 from add_pos_of_pos_of_nonneg h hc),
        Set.indicator_of_mem (show t ∈ Set.Ioi 0 from h),
        add_sub_cancel_right,posPart_of_nonneg h.le,neg_add_rev,Real.exp_add,mul_assoc]
    _ = _ := by rw [integral_const_mul,integral_exp_first,mul_one]

variable {X : Type} [Fintype X] [Nonempty X]

omit [Nonempty X] in
lemma measurable_envelope (Y b : X → ℝ) : Measurable (env Y b) :=
  measurable_const.max (Measurable.iSup fun _ => (measurable_id.mul
    measurable_const).sub measurable_const)

/-- Integrability with nonnegative intercepts. -/
lemma integrable_charge_kernel (Y : X → ℝ) {b} (hb : ∀ i, 0 ≤ b i) :
    IntegrableOn (fun t => Real.exp (-t) * env Y b t) (Set.Ioi 0) := by
  obtain ⟨M,hM⟩ := Finite.bddAbove_range Y
  refine (integrable_exp_first.integrable.mul_const M⁺).mono'
    ((measurable_id.neg.exp.mul (measurable_envelope ..)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (env_nonneg ..)),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact env_le (by positivity) (fun i => (sub_le_self _ (hb i)).trans
    (mul_le_mul_of_nonneg_left ((hM (Set.mem_range_self i)).trans (le_posPart _)) ht))

variable {π Y Z : X → ℝ} {s t : ℝ}

lemma Bid.add (h : Bid π Y s) (k : Bid π Z t) :
    Bid π (Y+Z) (s+t) := by
  intro ε hε
  obtain ⟨b,hb,hb'⟩ := h _ (half_pos hε)
  obtain ⟨c,hc,hc'⟩ := k _ (half_pos hε)
  refine ⟨b+c,fun i => add_nonneg (hb i) (hc i), ?_⟩
  have e : charge (Y+Z) (b+c) ≤ charge Y b + charge Z c := by
    unfold charge
    have u := (integrable_charge_kernel Y hb).integrable
    have v := (integrable_charge_kernel Z hc).integrable
    rw [← integral_add u v]
    apply integral_mono_of_nonneg
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (env_nonneg ..))
      (u.add v)
    filter_upwards with z
    simp only [Pi.add_apply]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply env_le (add_nonneg (env_nonneg ..) (env_nonneg ..)); intro i
    simp only [Pi.add_apply]
    linarith [le_env Y b z i, le_env Z c z i]
  simp only [Pi.add_apply,mul_add,finsum_eq_sum_of_fintype,
    Finset.sum_add_distrib] at hb' hc' ⊢
  linarith

private lemma layer {p a : ℝ} (hp : p ∈ Set.Icc 0 1) (ha : 0 ≤ a)
    (A : X → Prop) [DecidablePred A] (he : ∑ i, (if A i then π i else 0) = p) :
    Bid π (fun i => if A i then a else 0) (a * (p * (1 - Real.log p))) := by
  intro ε hε
  obtain ⟨c,hc,cheap⟩ : ∃ c : ℝ, 0 ≤ c ∧
      a * Real.exp (-c) + a*c*p ≤ a * (p * (1 - Real.log p)) + ε := by
    rcases hp.1.eq_or_lt' with h|h
    · rw [h]
      obtain ⟨c,hc,h⟩ := ((eventually_ge_atTop 0).and
        ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul a).eventually
          (gt_mem_nhds (show a * 0 < ε by simpa using hε)))).exists
      exact ⟨c,hc,by simpa using h.le⟩
    · exact ⟨-Real.log p,neg_nonneg.mpr (Real.log_nonpos hp.1 hp.2),
        by rw [neg_neg,Real.exp_log h]; linarith⟩
  refine ⟨fun i => if A i then a*c else 0, fun i => by simp only; split <;> positivity, ?_⟩
  refine le_trans (add_le_add ?_ ?_) cheap
  · unfold charge
    rw [← stop_loss hc, ← integral_const_mul]
    apply integral_mono_of_nonneg
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (env_nonneg ..))
    · apply Integrable.const_mul
      by_contra h
      exact (Real.exp_pos _).ne' ((stop_loss hc).symm.trans (integral_undef h))
    filter_upwards with z
    rw [mul_left_comm a]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine env_le (by positivity) (fun i => ?_)
    split
    · linarith [mul_le_mul_of_nonneg_left (le_posPart (z-c)) ha]
    rw [mul_zero,sub_zero]; positivity
  · rw [← he,Finset.mul_sum,finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum fun i _ => by by_cases h : A i <;> simp [h,mul_comm]

private def curve (π Y : X → ℝ) (t : ℝ) :=
  tail π Y t * (1 - Real.log (tail π Y t))

private lemma quantile_ind (hπ : ∀ i, 0 ≤ π i) (h1 : ∑ i, π i = 1)
    (S : Finset ℝ) (hS : ∀ x ∈ S, 0 ≤ x) (hY : ∀ i, Y i ∈ insert 0 S) :
    IntegrableOn (curve π Y) (Set.Ici 0) ∧ Bid π Y (quantile π Y) := by
  induction S using Finset.induction_on_max generalizing Y with
  | empty =>
    have hy i : Y i = 0 := by simpa using hY i
    have h : curve π Y =ᵐ[volume.restrict (Set.Ici 0)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with z (hz : 0 ≤ z)
      simp [curve,tail,hy,hz.not_gt]
    have h0 : quantile π Y = 0 := by
      rw [quantile,← integral_Ici_eq_integral_Ioi]
      change ∫ z in _, curve π Y z = _
      rw [integral_congr_ae h]; simp
    refine ⟨(integrable_zero ..).congr h.symm, ?_⟩
    rw [h0]
    simpa [show Y = fun _ => 0 from funext hy] using
      (layer (π := π) (p := 0) (by simp) (le_refl 0) (fun _ => False) (by simp))
  | insert s S hmax ih =>
    let r := (insert 0 S).max' (by simp)
    have hr : r ∈ insert 0 S := Finset.max'_mem ..
    have hr0 : 0 ≤ r := Finset.le_max' _ _ (by simp)
    have hrs : r ≤ s := by
      refine Finset.max'_le _ _ _ fun x hx => ?_
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hS s (by simp)
      · exact (hmax x hx).le
    have key i (hne : Y i ≠ s) : Y i ∈ insert 0 S := by simpa [hne] using hY i
    have key' i (hne : Y i ≠ s) : Y i ≤ r := Finset.le_max' _ _ (key i hne)
    let Z i := if Y i = s then r else Y i
    obtain ⟨hi,hb⟩ := ih (Y := Z) (fun x hx => hS x (by simp [hx])) (fun i => by
      dsimp [Z]
      split
      · exact hr
      · exact key i ‹_›)
    let p := ∑ i, if Y i = s then π i else 0
    have hp : p ∈ Set.Icc 0 1 := by
      constructor
      · exact Finset.sum_nonneg fun i _ => by split; exact hπ i; exact le_rfl
      rw [← h1]
      exact Finset.sum_le_sum fun i _ => by split; exact le_rfl; exact hπ i
    let w := p * (1 - Real.log p)
    let g := (Set.Ico r s).indicator (fun _ => w)
    have e : curve π Y = curve π Z + g := by
      funext t
      simp only [Pi.add_apply,g,curve]
      by_cases h : t ∈ Set.Ico r s
      · have hz : tail π Z t = 0 := by
          refine finsum_eq_zero_of_forall_eq_zero (fun i => ite_eq_right (not_lt.mpr (le_trans ?_ h.1)))
          dsimp [Z]
          split
          · exact le_rfl
          exact key' i ‹_›
        have hy : tail π Y t = p := by
          rw [tail,finsum_eq_sum_of_fintype]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases he : Y i = s
          · simp [he,h.2]
          simp [he,((key' i he).trans h.1).not_gt]
        rw [hz,hy,Set.indicator_of_mem h,zero_mul,zero_add]
      have hy : tail π Y t = tail π Z t := by
        have e : t < s ↔ t < r := ⟨fun ht => lt_of_not_ge (fun hh => h ⟨hh,ht⟩),fun ht => ht.trans_le hrs⟩
        refine finsum_congr fun i => ?_
        by_cases he : Y i = s
        · simp [he,Z,e]
        simp [Z,he]
      rw [hy,Set.indicator_of_notMem h,add_zero]
    have hg : IntegrableOn g (Set.Ici 0) :=
      ((integrable_indicator_iff measurableSet_Ico).mpr
        (integrableOn_const (by simp))).integrableOn
    refine ⟨e.symm ▸ hi.add hg,?_⟩
    have hc : quantile π Y = quantile π Z + (s-r) * w := by
      simp only [quantile, ← integral_Ici_eq_integral_Ioi]
      change ∫ z in _, curve π Y z = _
      rw [e,integral_add' hi hg,setIntegral_indicator measurableSet_Ico,
        Set.inter_eq_right.mpr (show Set.Ico r s ⊆ Set.Ici 0 from fun _ hx => hr0.trans hx.1),
        setIntegral_const,
        Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hrs)]
      rfl
    rw [hc]
    have ez : Y = Z + (fun i => if Y i = s then s-r else 0) := by
      ext i
      by_cases h : Y i = s <;> simp [Z,h]
    rw [ez]
    exact hb.add (layer hp (sub_nonneg.mpr hrs) _ rfl)

theorem quantileLaw : QuantileLaw where
  bid_quantile {X} _ {π Y} hπ h1 hY := by
    let := Fintype.ofFinite X
    rw [finsum_eq_sum_of_fintype] at h1
    have : Nonempty X := by
      rcases isEmpty_or_nonempty X with h|h
      · simp at h1
      · exact h
    exact (quantile_ind hπ h1 (Finset.univ.image Y) (by simpa)
      (fun i => by simp)).2

/-- Simple bid by a second moment. -/
lemma simple_bid {c : ℝ} (hc : 0 ≤ c) (hπ : ∀ i, 0 ≤ π i)
    (h : ∀ i, Y i ≤ c + Z i) :
    Bid π Y (2 * (c + Real.sqrt (∑ i, π i * (Z i)^2))) := by
  intro ε hε
  let S := ∑ i, π i * (Z i)^2
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ => mul_nonneg (hπ i) (sq_nonneg _))
  let e := Real.sqrt S + ε
  have he : 0 < e := by unfold e; positivity
  let b i := (Z i)^2 / (2*e)
  refine ⟨b, fun i => by unfold b; positivity, ?_⟩
  have cost : (∑ᶠ i, π i * b i) ≤ Real.sqrt S := by
    simp only [finsum_eq_sum_of_fintype,b, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    change S ≤ _
    unfold e
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg S]
  have bound : charge Y b ≤ c + e := by
    calc
      _ ≤ ∫ t in Set.Ioi 0, Real.exp (-t) * t * c + Real.exp (-t) * t^2 * (e/2) := by
        apply integral_mono_of_nonneg
          (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (env_nonneg ..))
          ((integrable_exp_first.integrable.mul_const _).add
            ((integrable_exp_moment 2).integrable.mul_const _))
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        simp only [Pi.add_apply, mul_assoc, ← mul_add]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply env_le (by positivity)
        intro i
        have hz : t * Z i - t^2*(e/2) ≤ b i :=
          (le_div_iff₀ (by positivity)).mpr (by linarith [sq_nonneg (t*e - Z i)])
        linarith [mul_le_mul_of_nonneg_left (h i) ht.le]
      _ = _ := by
        rw [integral_add (integrable_exp_first.integrable.mul_const _)
          ((integrable_exp_moment 2).integrable.mul_const _),
          integral_mul_const,integral_mul_const, integral_exp_first,integral_exp_moment]
        norm_num [Nat.factorial]
        ring
  unfold e S at *
  linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi
