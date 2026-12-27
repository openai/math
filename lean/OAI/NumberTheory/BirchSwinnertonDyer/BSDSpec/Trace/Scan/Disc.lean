module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discrepancy functional on log intervals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan

open Sums MeasureTheory Filter
open scoped Topology ComplexConjugate
open Set Real

variable {ι : Type} {q : ι → ℕ} {c : ι → ℂ} {M : ℂ}
variable {a b : ℝ} {J : Set ℝ}
/-- Discrepancy from main term with mean `M`. Used when `GoodQ q`, `J` a bounded interval. -/
def disc (q : ι → ℕ) (c : ι → ℂ) (M : ℂ) (J : Set ℝ) (w : ℝ → ℂ) : ℂ :=
  (∑ᶠ v ∈ {v | log (q v) ∈ J}, (log (q v) : ℂ) * c v * w (log (q v))) -
    M * ∫ t in J, (exp t : ℂ) * w t

structure Clip (J : Set ℝ) (a b : ℝ) : Prop where
  ord : J.OrdConnected
  sub : J ⊆ Icc a b

namespace Clip

lemma icc : Clip (Icc a b) a b := ⟨ordConnected_Icc, Subset.rfl⟩

lemma ms (h : Clip J a b) : MeasurableSet J := h.ord.measurableSet

lemma finite (h : Clip J a b) : volume J ≠ ⊤ := (measure_mono h.sub |>.trans_lt
  isCompact_Icc.measure_lt_top).ne

end Clip

lemma logFloor : 0 < log 2 := log_pos (by norm_num)
lemma logRoof : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

variable (g : GoodQ q)
include g

lemma q_two (v : ι) : 2 ≤ (q v : ℝ) := by exact_mod_cast g.ge v

lemma q_pos (v : ι) : 0 < (q v : ℝ) := lt_of_lt_of_le (by norm_num) (q_two g v)

lemma log_floor (v : ι) : log 2 ≤ log (q v) :=
  log_le_log (by norm_num) (q_two g v)

lemma log_pos' (v : ι) : 0 < log (q v) := logFloor.trans_le (log_floor g v)

lemma q_finite (x : ℝ) : {v | (q v : ℝ) ≤ x}.Finite :=
  (g.preimage (finite_Iic ⌊x⌋₊)).subset (fun _ h => Nat.le_floor h)

lemma Clip.finite_pre (h : Clip J a b) : {v | log (q v) ∈ J}.Finite :=
  (q_finite g (exp b)).subset (fun v hv => (log_le_iff_le_exp (q_pos g v)).mp (h.sub hv).2)

omit g

variable {w w' : ℝ → ℂ}

lemma disc_congr (m : MeasurableSet J) (h : EqOn w w' J) :
    disc q c M J w = disc q c M J w' := by
  unfold disc
  exact congrArg₂ (· - ·) (finsum_mem_congr rfl fun _ hv => by rw [h hv])
    (congrArg (M * ·) (setIntegral_congr_fun m fun _ ht => by rw [h ht]))

lemma disc_empty : disc q c M ∅ w = 0 := by simp [disc]

lemma finsum_move {s t : Set ι} {f k : ι → ℂ} (ht : t ⊆ s)
    (h : ∀ i ∈ s, i ∉ t → f i = 0) (hk : ∀ i ∈ t, f i = k i) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ t, k i :=
  (finsum_mem_inter_support_eq' f s t fun i hi =>
    ⟨fun hs => by_contra fun hn => hi (h i hs hn), fun ht' => ht ht'⟩).trans
    (finsum_mem_congr rfl hk)

lemma disc_indicator {S : Set ℝ} (m : MeasurableSet S) :
    disc q c M J (S.indicator w) = disc q c M (J ∩ S) w := by
  unfold disc
  simp_rw [← indicator_mul_right S (fun t => (exp t : ℂ)) w]
  rw [setIntegral_indicator m]
  refine congrArg (· - _) (finsum_move (fun _ h => h.1) ?_ ?_)
  · intro i hi hn
    rw [indicator_of_notMem (fun h => hn ⟨hi, h⟩), mul_zero]
  · intro i hi
    rw [indicator_of_mem hi.2]

lemma disc_mul (z : ℂ) :
    disc q c M J (fun t => w t * z) = disc q c M J w * z := by
  unfold disc
  simp_rw [← mul_assoc]
  rw [sub_mul, finsum_mem_mul, integral_mul_const, ← mul_assoc]

lemma disc_const (z : ℂ) : disc q c M J (fun _ => z) = disc q c M J 1 * z := by
  rw [← disc_mul]; simp

lemma Clip.in_exp (h : Clip J a b) (i : IntegrableOn w J) :
    IntegrableOn (fun t => (exp t : ℂ) * w t) J :=
  i.integrable.bdd_mul (by fun_prop) (c := exp b)
    ((ae_restrict_mem h.ms).mono fun t ht => by simp [(h.sub ht).2])

include g

lemma Clip.disc_sub (h : Clip J a b) (i : IntegrableOn w J) (i' : IntegrableOn w' J) :
    disc q c M J (fun t => w t - w' t) = disc q c M J w - disc q c M J w' := by
  unfold disc; simp_rw [mul_sub]
  rw [finsum_mem_sub_distrib _ _ (h.finite_pre g), integral_sub (h.in_exp i) (h.in_exp i')]
  ring

lemma Clip.disc_add (h : Clip J a b) (i : IntegrableOn w J) (i' : IntegrableOn w' J) :
    disc q c M J (fun t => w t + w' t) = disc q c M J w + disc q c M J w' := by
  unfold disc; simp_rw [mul_add]
  rw [finsum_mem_add_distrib (h.finite_pre g), integral_add (h.in_exp i) (h.in_exp i')]
  ring

lemma Clip.swap (h : Clip J a b) (G : ℝ → ℝ → ℂ) (m : Measurable (Function.uncurry G))
    {d e : ℝ} {C : ℝ} (hc : ∀ u ∈ Icc d e, ∀ t ∈ J, ‖G u t‖ ≤ C) :
    disc q c M J (fun t => ∫ u in Icc d e, G u t) =
      ∫ u in Icc d e, disc q c M J (G u) := by
  have ip : Integrable (Function.uncurry fun u t => (exp t : ℂ) * G u t)
      ((volume.restrict (Icc d e)).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    refine IntegrableOn.of_bound ?_ ((Measurable.mul (by fun_prop) m).aestronglyMeasurable)
      (exp b * C) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (lt_top_iff_ne_top.mpr h.finite)
    · filter_upwards [ae_restrict_mem (measurableSet_Icc.prod h.ms)]
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      simp [Function.uncurry]
      exact mul_le_mul (exp_le_exp.mpr (h.sub ht).2) (hc _ hu _ ht)
        (by positivity) (by positivity)
  have iv : ∀ v ∈ (h.finite_pre g).toFinset, Integrable
      (fun u => (log (q v) : ℂ) * c v * G u (log (q v))) (volume.restrict (Icc d e)) := by
    intro v hv
    apply Integrable.const_mul
    exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
      (m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_Icc).mono fun u hu =>
        hc u hu _ ((h.finite_pre g).mem_toFinset.mp hv))
  unfold disc
  simp_rw [finsum_mem_eq_finite_toFinset_sum _ (h.finite_pre g)]
  have ih := ip.integral_prod_left.const_mul M
  simp only [Function.uncurry] at ih
  rw [integral_sub (integrable_finsetSum _ iv) ih,
    integral_finsetSum _ iv, integral_const_mul, integral_integral_swap ip]
  simp_rw [integral_const_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan
