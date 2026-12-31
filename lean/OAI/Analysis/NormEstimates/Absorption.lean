module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Absorption

Often we have a family of inequalities parameterized by a real budget;
we want to show they hold at budget A by showing that any larger budget
at which they hold can be improved. This file factors out the “take the
least budget” argument. Avoid constructing explicit sup norms (weighted
or unweighted) and reasoning repeatedly about nonempty domains.
-/

namespace OAI.Analysis

@[expose] public section

namespace NormEstimates

/-- A least-price test. The class of acceptable budgets is upward closed
and closed under right limits. Equivalently `P r` means “price ≤ r” for
some price in the extended reals. -/
structure AbsorptionTest (P : ℝ → Prop) : Prop where
  mono : ∀ {a b}, P a → a ≤ b → P b
  of_gt : ∀ {a}, (∀ b > a, P b) → P a

namespace AbsorptionTest

variable {P Q : ℝ → Prop} {a q : ℝ}

theorem both (h : AbsorptionTest P) (k : AbsorptionTest Q) : AbsorptionTest (fun r => P r ∧ Q r) where
  mono hpq le := ⟨h.mono hpq.1 le, k.mono hpq.2 le⟩
  of_gt hr := ⟨h.of_gt fun b hb => (hr b hb).1, k.of_gt fun b hb => (hr b hb).2⟩

theorem all {ι : Sort*} {P : ℝ → ι → Prop} (h : ∀ i, AbsorptionTest (fun r => P r i)) :
    AbsorptionTest (fun r => ∀ i, P r i) where
  mono hp le i := (h i).mono (hp i) le
  of_gt hr i := (h i).of_gt fun b hb => hr b hb i

theorem bound (x : ℝ) : AbsorptionTest (fun r => x ≤ r) :=
  ⟨le_trans, fun h => le_of_forall_gt_imp_ge_of_dense h⟩

theorem bounds {ι : Sort*} (f : ι → ℝ) : AbsorptionTest (fun r => ∀ x, f x ≤ r) :=
  .all fun _ => .bound _

theorem boundsOn {ι : Type*} (f : ι → ℝ) (s : Set ι) :
    AbsorptionTest (fun r => ∀ x ∈ s, f x ≤ r) :=
  .all fun _ => .all fun _ => .bound _

theorem scale (h : AbsorptionTest P) (ha : 0 ≤ a) : AbsorptionTest (fun r => P (a * r)) where
  mono hp le := h.mono hp (mul_le_mul_of_nonneg_left le ha)
  of_gt {r} hr := by
    rcases ha.eq_or_lt with rfl | pos
    · simpa only [zero_mul] using hr _ (lt_add_one r)
    · refine h.of_gt fun b hb => ?_
      rw [← mul_div_cancel₀ b pos.ne']
      exact hr _ ((lt_div_iff₀' pos).mpr hb)

theorem scaleRight (h : AbsorptionTest P) (ha : 0 ≤ a) : AbsorptionTest (fun r => P (r * a)) := by
  simpa only [mul_comm a] using h.scale ha

theorem best (h : AbsorptionTest P) (hp : ∃ r, P r) (lb : ∀ r, P r → a ≤ r) :
    ∃ r, P r ∧ ∀ s, P s → r ≤ s := by
  have ne : {r | P r}.Nonempty := hp
  have bd : BddBelow {r | P r} := ⟨a, lb⟩
  refine ⟨_, h.of_gt (fun b hb => ?_), fun _ => csInf_le bd⟩
  obtain ⟨r, hr, lt⟩ := exists_lt_of_csInf_lt ne hb
  exact h.mono hr lt.le

/-- Absorption by improving any budget larger than the target. -/
theorem absorb (h : AbsorptionTest P) (hp : ∃ r, P r)
    (improve : ∀ r > a, P r → ∃ s < r, P s) :
    P a := by
  by_contra ha
  have low (r) (hr : P r) : a < r := lt_of_not_ge fun le => ha (h.mono hr le)
  obtain ⟨r, hr, min⟩ := h.best hp (fun r p => (low r p).le)
  obtain ⟨s, lt, hs⟩ := improve r (low r hr) hr
  exact lt.not_ge (min s hs)

theorem absorb_max (h : AbsorptionTest P) (ha : 0 ≤ a) (hq : q < 1)
    (hp : ∃ r, P r) (improve : ∀ r > a, P r → P (max a (q * r))) :
    P a :=
  h.absorb hp fun r hr p =>
    ⟨_, max_lt hr (mul_lt_of_lt_one_left (ha.trans_lt hr) hq), improve r hr p⟩

theorem absorb_zero (h : AbsorptionTest P) (hq : q < 1)
    (hp : ∃ r, P r) (improve : ∀ r > 0, P r → P (q * r)) :
    P 0 :=
  h.absorb hp fun r hr p => ⟨_, mul_lt_of_lt_one_left hr hq, improve r hr p⟩

theorem absorb_half (h : AbsorptionTest P)
    (hp : ∃ r, P r) (improve : ∀ r > 2 * a, P r → P (a + r / 2)) :
    P (2 * a) :=
  h.absorb hp fun r hr p => ⟨_, by linarith, improve r hr p⟩

end AbsorptionTest

/-- There is an acceptable budget nearly as good as every other one. -/
theorem exists_near_min {P : ℝ → Prop} {a δ : ℝ}
    (hd : 0 < δ) (hp : ∃ b, P b) (lb : ∀ r, P r → a ≤ r) :
    ∃ r, P r ∧ ∀ s, P s → r < s + δ := by
  obtain ⟨r, hr, lt⟩ := exists_lt_of_csInf_lt (s := {r | P r}) hp (lt_add_of_pos_right _ hd)
  exact ⟨r, hr, fun _ hs => lt.trans_le (add_le_add (csInf_le ⟨a, lb⟩ hs) le_rfl)⟩

/-- Finite descent down to a positive target budget.
Does *not* require a closed or even monotone price test. -/
theorem absorb_to_pos {P : ℝ → Prop} {a b q : ℝ}
    (ha : 0 < a) (hq : q < 1) (hab : a ≤ b) (hb : P b)
    (step : ∀ r, a < r → r ≤ b → P r → P (max a (q * r))) :
    P a := by
  obtain ⟨r, ⟨lo, hi, hr⟩, lt⟩ := exists_near_min (P := fun r => a ≤ r ∧ r ≤ b ∧ P r)
    (mul_pos (sub_pos.mpr hq) ha) ⟨b, hab, le_rfl, hb⟩ (fun _ h => h.1)
  rcases lo.eq_or_lt with rfl | hlo
  · exact hr
  have k := step r hlo hi hr
  rcases le_total (q * r) a with le | le
  · rwa [max_eq_left le] at k
  rw [max_eq_right le] at k
  have h := lt _ ⟨le, (mul_lt_of_lt_one_left (ha.trans hlo) hq).le.trans hi, k⟩
  linarith only [h, mul_le_mul_of_nonneg_left lo (sub_pos.mpr hq).le]

/-- Halving special case. -/
theorem absorb_halving {P : ℝ → Prop} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : P b)
    (step : ∀ r, a ≤ r → r ≤ b → P r → P (max a (r / 2))) :
    P a := by
  refine absorb_to_pos ha (q := 2⁻¹) (by norm_num) hab hb fun r lo hi hr => ?_
  rw [inv_mul_eq_div]
  exact step r lo.le hi hr

end NormEstimates

end

end OAI.Analysis
