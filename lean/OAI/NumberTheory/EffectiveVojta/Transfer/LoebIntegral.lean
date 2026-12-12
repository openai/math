module

public import OAI.NumberTheory.EffectiveVojta.Transfer.LoebMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Loeb integration

To prove the integral formula for every controlled cost `x`, bound
the signed discrepancy `err x` **uniformly**, by induction on a control
constant; apply to arbitrary multiples of `x`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Transfer.Loeb

namespace Density

open Set MeasureTheory
open scoped ENNReal Classical

variable {R A P : Type*}
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Lattice A] [IsOrderedAddMonoid A] [Module R A]
variable {L : Costs R A P} (D : Density L) {x y : A}

def ratio (x : A) (v : D.Spot) : R := L.eval v.place x / L.eval v.place D.d

def read (x : A) (v : D.Spot) : ℝ := st (D.ratio x v)

lemma limited_ratio (hx : Controlled D.d x) (v : D.Spot) : Limited (D.ratio x v) :=
  (hx.modest _ (L.eval_mono v.place)).limited_div

private lemma level (x : A) (t : R) : MeasurableSet {v : D.Spot | D.ratio x v < t} := by
  have e : {v : D.Spot | D.ratio x v < t} = {v | 0 < L.eval v.place (t • D.d - x)} := by
    ext v
    simp only [mem_ofPred_eq, ratio, div_lt_iff₀ v.pos, map_sub, map_smul, smul_eq_mul, sub_pos]
  rw [e]
  exact D.measurableSet (D.pos_event _)

lemma measurable (x : A) : Measurable (D.read x) := by
  have ge (y : A) (t : R) : Measurable fun v => t ≤ D.ratio y v := by
    simpa only [not_lt] using (measurableSet_setOfPred.mp (D.level y t)).not
  have lm : Measurable fun v => Limited (D.ratio x v) := by
    simp only [Limited, abs_le]
    refine Measurable.exists fun n => (ge x _).and ?_
    simpa only [ratio, map_neg, neg_div, neg_le_neg_iff] using ge (-x) (-(n : R))
  change @Measurable _ _ _ (borel ℝ) _
  rw [Real.borel_eq_generateFrom_Iio_rat, iUnion_singleton_eq_range]
  apply measurable_generateFrom
  rintro _ ⟨q, rfl⟩
  have key (a : R) : st a < q ↔
      (Limited a ∧ ∃ r : ℚ, r < q ∧ a < r) ∨ (¬ Limited a ∧ 0 < (q : ℝ)) := by
    by_cases ha : Limited a
    · simp only [ha.st_lt_rat_iff, ha, true_and, not_true_eq_false, false_and, or_false]
    · have hz : st a = 0 := by_contra fun hn => ha (limited_of_st_ne hn)
      simp [hz, ha]
  change MeasurableSet {v | st (D.ratio x v) < q}
  simp only [key, measurableSet_setOfPred]
  refine (lm.and ?_).or (lm.not.and measurable_const)
  exact Measurable.exists fun r => measurable_const.and (measurableSet_setOfPred.mp (D.level x r))

lemma integrable (hx : Controlled D.d x) : Integrable (D.read x) D.μ := by
  obtain ⟨n, hn⟩ := id hx
  refine Integrable.of_bound (D.measurable x).aestronglyMeasurable n
    (.of_forall fun v => ?_)
  have hr : |D.ratio x v| ≤ (n : R) := by
    rw [ratio, abs_div, abs_of_pos v.pos, div_le_iff₀ v.pos]
    simpa only [map_nsmul, nsmul_eq_mul] using L.abs_le_iff.mp hn v.place
  simpa only [Real.norm_eq_abs, read, st_abs, st_natCast] using
    ((D.limited_ratio hx v).abs.st_le (Limited.natCast n) hr)

private def err (x : A) : ℝ := (∫ v, D.read x v ∂D.μ) - st (L.mean x)

private lemma add (hx : Controlled D.d x) (hy : Controlled D.d y) :
    D.err (x + y) = D.err x + D.err y := by
  have e : D.read (x + y) = fun v => D.read x v + D.read y v := by
    ext v
    rw [read, read, read, ← (D.limited_ratio hx v).st_add (D.limited_ratio hy v)]
    simp [ratio, add_div]
  simp only [err, e, integral_add (D.integrable hx) (D.integrable hy), map_add,
    (D.limited hx).st_add (D.limited hy)]
  exact add_sub_add_comm _ _ _ _

private lemma indicator {s : Set D.Spot} (hx : D.Indicator s x) : D.err x = 0 := by
  have e : D.read x = s.indicator (fun _ => 1) := by
    ext v
    by_cases h : v ∈ s <;> simp [read, ratio, hx.eval, h, v.pos.ne']
  rw [err, e, integral_indicator (D.measurableSet hx.mem), setIntegral_const, D.real_eq hx,
    smul_eq_mul, mul_one, sub_self]

private lemma nsmul (hx : Controlled D.d x) (n : ℕ) : D.err (n • x) = n * D.err x := by
  induction n with
  | zero => simp [D.indicator D.zero]
  | succ n ih =>
    rw [succ_nsmul, D.add (hx.nsmul n) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Inductively peel off indicator layers. -/
private lemma bound_aux (n : ℕ) (hx : Controlled D.d x)
    (hl : -D.d ≤ x) (hu : x ≤ n • D.d) : D.err x ≤ st (L.mean D.d) := by
  induction n generalizing x with
  | zero =>
    rw [zero_smul] at hu
    have hint : (∫ v, D.read x v ∂D.μ) ≤ 0 := by
      apply integral_nonpos
      intro v
      have he := L.eval_mono v.place hu
      rw [map_zero] at he
      exact st_nonpos (div_nonpos_of_nonpos_of_nonneg he v.pos.le)
    have he := (D.limited D.ctrl.neg).st_le (D.limited hx) (L.mean_mono hl)
    rw [map_neg, st_neg] at he
    rw [err]
    linarith only [he, hint]
  | succ n ih =>
    obtain ⟨y, hy⟩ := D.pos_event x
    have hc := hx.sub hy.ctrl
    have e := D.add hc hy.ctrl
    rw [sub_add_cancel, D.indicator hy, add_zero] at e
    rw [e]
    apply ih hc
    · refine D.le D.ctrl.neg hc fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rename_i h
        rw [mem_ofPred_eq] at h
        rw [map_neg, le_sub_iff_add_le, neg_add_cancel]
        exact h.le
      · rw [sub_zero]
        exact L.eval_mono _ hl
    · refine D.le hc (D.ctrl.nsmul n) fun v => ?_
      rw [map_sub, hy.eval]
      split
      · rw [sub_le_iff_le_add, ← map_add, ← succ_nsmul]
        exact L.eval_mono _ hu
      · rename_i h
        rw [mem_ofPred_eq, not_lt] at h
        rw [sub_zero]
        exact h.trans (L.eval_nonneg (nsmul_nonneg D.nonneg _) _)

private lemma bound (hx : Controlled D.d x) : D.err x ≤ st (L.mean D.d) := by
  obtain ⟨n, hn⟩ := id hx
  rw [abs_le'] at hn
  have e := D.add hx (D.ctrl.nsmul n)
  rw [D.nsmul D.ctrl, D.indicator D.one, mul_zero, add_zero] at e
  rw [← e]
  refine D.bound_aux (n + n) (hx.add (D.ctrl.nsmul _)) ?_ ?_
  · exact (neg_nonpos.mpr D.nonneg).trans (neg_le_iff_add_nonneg'.mp hn.2)
  · rw [add_nsmul]
    exact add_le_add hn.1 le_rfl

private lemma nonpos (hx : Controlled D.d x) : D.err x ≤ 0 := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_lt_nsmul h (st (L.mean D.d))
  rw [nsmul_eq_mul, ← D.nsmul hx] at hn
  exact hn.not_ge (D.bound (hx.nsmul n))

theorem integral (hx : Controlled D.d x) :
    ∫ v, D.read x v ∂D.μ = st (L.mean x) := by
  suffices D.err x = 0 from sub_eq_zero.mp this
  apply le_antisymm (D.nonpos hx)
  have e := D.add hx hx.neg
  rw [add_neg_cancel, D.indicator D.zero] at e
  exact e.le.trans (add_le_of_nonpos_right (D.nonpos hx.neg))

end Density

end OAI.NumberTheory.EffectiveVojta.Transfer.Loeb
