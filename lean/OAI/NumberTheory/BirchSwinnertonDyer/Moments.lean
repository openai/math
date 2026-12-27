module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Series
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Triangle

/-!
# Positive moments
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSDSpec.Taylor.Page

open Complex Filter Set Topology
open scoped ComplexOrder

theorem weight_range {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : 0 < t) :
    weight a t ∈ Ioo (0:ℝ) 1 := by
  unfold weight
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    exact lt_add_of_pos_right _ (by positivity)

def input (a : ℕ) (z : ℂ) := a * root z

theorem input_zero (a : ℕ) : input a 0 = a := by simp [input, root_zero]

theorem unit_input {a : ℕ} (ha : 0 < a) : UnitG (input a) :=
  (UnitG.const (by exact_mod_cast ha)).mul root_unit

theorem lc_input {a : ℕ} (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    lc (input a) n = -1 / (2*n) := by
  have h := lc_pow root_unit 2 n
  simp only [root_sq] at h
  have e := lc_affine one_pos 1 n hn
  simp only [one_mul, div_one, one_pow] at e
  unfold input
  rw [lc_mul (.const (by exact_mod_cast ha)) root_unit, lc_const, _root_.ite_eq_right hn.ne', zero_add]
  rw [e] at h
  push_cast at h
  linear_combination - h/2

end BSDSpec.Taylor.Page

namespace BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

variable (E : EC ℚ) [HalfPlane] {a : ℕ}

private theorem unit_H (ha : 0 < a) : UnitG (E.page.H ∘ input a) := by
  constructor
  · simpa [input_zero] using E.page_H_pos a
  · exact (E.page_H_entire _).comp (unit_input ha).analytic

private theorem unit_G (ha : 0 < a) : UnitG (E.page.G ∘ input a) :=
  ((unit_input ha).pow _).mul (E.unit_H ha)

private theorem radical_sum (ha : 0 < a) (n : ℕ) :
    HasSum (fun t : Half => E.page.m t * lc (tile t ∘ input a) n)
      (tc (E.page.radical a) n - E.page.r * lc (input a) n - lc (fun _ => E.page.B) n) := by
  have e : tc (E.page.radical a) n =
      E.page.r * lc (input a) n + lc (E.page.H ∘ input a) n := by
    rw [← lc_pow (unit_input ha),
      ← lc_mul ((unit_input ha).pow _) (E.unit_H ha)]
    rfl
  rw [e, add_sub_cancel_left]
  exact E.tile_sum _ (unit_input ha).analytic ⟨a, by simp [input_zero]⟩ _

omit [HalfPlane] in
private theorem tile_affine (ha : 0 < a) (t : Half) :
    tile t ∘ input a = fun z =>
      (1 - (weight a t:ℂ))⁻¹ * (1 - weight a t * z) := by
  ext z
  simp only [Function.comp_apply, tile, input, mul_pow, root_sq, weight]
  have ht : (t:ℝ) ≠ 0 := (show 0 < (t:ℝ) from t.prop).ne'
  have hne : (a:ℝ)^2 + (t:ℝ)^2 ≠ 0 := by positivity
  push_cast
  have hc : (a:ℂ)^2 + ((t:ℝ):ℂ)^2 ≠ 0 := by exact_mod_cast hne
  rw [one_sub_div hc]
  simp only [add_sub_cancel_left]
  field_simp; ring

omit [HalfPlane] in
private theorem real_sum {f : Half → ℝ} {c : ℂ}
    (h : HasSum (fun t => (f t:ℂ)) c) :
    HasSum f c.re ∧ c = (c.re : ℂ) := by
  have hf := summable_ofReal.mp h.summable
  rw [h.unique (hasSum_ofReal.mpr hf.hasSum), ofReal_re]
  exact ⟨hf.hasSum,rfl⟩

private theorem weight_eq (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    HasSum (fun t : Half => E.page.m t * weight a t ^ n) (E.page.v a n) ∧
      tc (E.page.radical a) n = E.page.g a n := by
  have hc : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h := E.radical_sum ha n
  rw [lc_const, _root_.ite_eq_right hn.ne', sub_zero, lc_input ha n hn] at h
  let s := -(n:ℂ) * tc (E.page.radical a) n - E.page.r/2
  have hs : HasSum (fun t : Half => ((E.page.m t * weight a t ^ n : ℝ):ℂ)) s := by
    convert! h.mul_left (-(n:ℂ)) using 1
    · ext t
      have hp : 0 < (1 - (weight a t:ℂ))⁻¹ := by
        exact_mod_cast inv_pos.mpr (sub_pos.mpr (weight_range ha t.prop).2)
      push_cast
      rw [tile_affine ha, lc_mul (.const hp) (.affine one_pos _), lc_const, _root_.ite_eq_right hn.ne',
        lc_affine one_pos _ n hn]
      field_simp; ring
    · unfold s; field_simp; ring
  obtain ⟨hs',he⟩ := real_sum hs
  have e : s.re = E.page.v a n := by simp [s,v,g]
  rw [e] at hs' he
  refine ⟨hs', ?_⟩
  unfold v s at he
  push_cast at he
  exact mul_left_cancel₀ (neg_ne_zero.mpr hc) (sub_left_inj.mp he)

private theorem base_eq (ha : 0 < a) :
    HasSum (fun t : Half => E.page.m t * -Real.log (1-weight a t))
      (E.page.g a 0 - E.page.r * Real.log a - Real.log E.page.B) ∧
      tc (E.page.radical a) 0 = E.page.g a 0 := by
  have ha' : 0 < (a:ℝ) := by positivity
  let s := tc (E.page.radical a) 0 - E.page.r * Real.log a - Real.log E.page.B
  have hs : HasSum (fun t : Half => ((E.page.m t * -Real.log (1-weight a t) : ℝ):ℂ)) s := by
    unfold s
    rw [ofReal_log ha'.le, ofReal_log E.page_B_pos.le, ofReal_natCast]
    have h := E.radical_sum ha 0
    rw [lc_zero, input_zero, lc_zero] at h
    refine h.congr_fun fun t => ?_
    rw [tile_affine ha, lc_zero, mul_zero, sub_zero, mul_one,
      ← Real.log_inv, ofReal_mul, ofReal_log (inv_nonneg.mpr
        (sub_nonneg.mpr (weight_range ha t.prop).2.le))]
    push_cast; rfl
  obtain ⟨hs',he⟩ := real_sum hs
  have e : s.re = E.page.g a 0 - E.page.r * Real.log a - Real.log E.page.B := by
    simp [s,g, log_re]
  rw [e] at hs' he
  refine ⟨hs', ?_⟩
  unfold s at he
  push_cast at he
  exact sub_left_inj.mp (sub_left_inj.mp he)

private theorem weight_series (ha : 0 < a) :
    HasSum (fun n => E.page.v a (n+1) / ((n:ℝ)+1))
      (E.page.g a 0 - E.page.r * Real.log a - Real.log E.page.B) := by
  let f (p : Half × ℕ) :=
    E.page.m p.1 * weight a p.1 ^ (p.2+1) / (p.2+1)
  have rows (t : Half) : HasSum (fun n => f (t,n))
      (E.page.m t * -Real.log (1-weight a t)) := by
    have h := weight_range ha t.prop
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_pos h.1).trans_lt h.2)
    simpa [f,mul_div_assoc] using hs.mul_left (E.page.m t:ℝ)
  have hp : 0 ≤ f := by
    intro p
    have hw := (weight_range ha p.1.prop).1
    dsimp [f]; positivity
  have hb := (E.base_eq ha).1
  have hs := ((summable_prod_of_nonneg hp).mpr ⟨fun t => (rows t).summable,
    hb.summable.congr fun t => (rows t).tsum_eq.symm⟩).hasSum
  rw [hb.unique (hs.prod_fiberwise rows)]
  refine ((Equiv.prodComm ℕ Half).hasSum_iff.mpr hs).prod_fiberwise fun n => ?_
  exact (E.weight_eq ha (n+1) (by omega)).1.div_const _

private theorem weight_tail (ha : 0 < a) (n : ℕ) :
    HasSum (fun k => E.page.v a (k+n+1) / ((k:ℝ)+n+1))
      (E.page.T a n - Real.log E.page.B) := by
  simp only [← Nat.cast_add]
  apply (hasSum_nat_add_iff n (f := fun k => E.page.v a (k+1) / ((k:ℝ)+1))).mpr
  convert! E.weight_series ha using 1
  unfold T
  rw [show ∑ j ∈ Finset.Icc 1 n, E.page.v a j / (j:ℝ) =
      ∑ i ∈ Finset.range n, E.page.v a (i+1) / ((i:ℝ)+1) from ?_]
  · ring
  · refine (Finset.sum_nbij' (fun i => i+1) (fun j => j-1) ?_ ?_ ?_ ?_ ?_).symm <;>
      simp <;> intros <;> omega

private def headWeight (a : ℕ) := weight a E.page.first

private theorem headRange (ha : 0 < a) :
    E.headWeight a ∈ Ioo (0:ℝ) 1 :=
  weight_range ha E.page_first_pos

private theorem head_le (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    E.headWeight a ^ n ≤ E.page.v a n := by
  have hp := (E.headRange ha).1
  apply le_trans _ (le_hasSum (E.weight_eq ha n hn).1
    ⟨E.page.first,E.page_first_pos⟩ fun t _ =>
      mul_nonneg (by positivity) (pow_nonneg (weight_range ha t.prop).1.le _))
  apply le_mul_of_one_le_left (pow_pos hp _).le
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr E.page_first.1.2

theorem v_pos (ha : 0 < a) (n : ℕ) (hn : 0 < n) : 0 < E.page.v a n :=
  lt_of_lt_of_le (pow_pos (E.headRange ha).1 n) (E.head_le ha n hn)

private theorem head_decay (ha : 0 < a) (n k : ℕ) (hn : 0 < n) :
    E.page.v a (n+k) ≤ E.headWeight a ^ k * E.page.v a n := by
  refine hasSum_le (fun t => ?_) (E.weight_eq ha (n+k) (by omega)).1
    ((E.weight_eq ha n hn).1.mul_left _)
  by_cases ht : E.page.m t = 0
  · simp [ht]
  rw [pow_add, ← mul_assoc, mul_comm (E.headWeight a ^ k)]
  have hw := (weight_range ha t.prop).1
  gcongr
  unfold headWeight weight
  have hp := E.page_first_pos
  gcongr
  exact E.page_first.2 ⟨t.prop,ht⟩

private theorem radical_real (ha : 0 < a) (n : ℕ) :
    tc (E.page.radical a) n = E.page.g a n := by
  cases n with
  | zero => exact (E.base_eq ha).2
  | succ n => exact (E.weight_eq ha _ (by omega)).2

private theorem linear_eq (ha : 0 < a) (n : ℕ) :
    tc (E.page.linear a) n =
      ((∑ j ∈ Finset.range (n+1), E.page.g a j *
        ((2*Polynomial.X-Polynomial.X^2)^j : Polynomial ℝ).coeff n : ℝ):ℂ) := by
  rw [triangle_formula _ _ (E.unit_G ha).log]
  simp only [E.radical_real ha, ofReal_sum, ofReal_mul]

theorem page_moments (ha : 0 < a) : E.page.Moments a where
  base := by
    simpa using pos_real (E.page_G_pos (x := a) (by positivity))
  real_g := E.radical_real ha
  real_h j := by unfold h; rw [E.linear_eq ha, ofReal_re]
  triangle n := by dsimp only; unfold h; rw [E.linear_eq ha, ofReal_re]
  weights n hn := (E.weight_eq ha n hn).1
  decay := ⟨_, E.headRange ha, fun n hn =>
    ⟨E.v_pos ha n hn, by simpa using E.head_decay ha n 1 hn⟩⟩
  below n := sub_nonneg.mp ((E.weight_tail ha n).nonneg fun k =>
    div_nonneg (E.v_pos ha _ (by omega)).le (by positivity))
  error n ρ hn hρ hv := by
    have hw : E.headWeight a ≤ ρ := by
      by_contra! he
      exact (pow_lt_pow_left₀ he hρ.1 hn.ne').not_ge ((E.head_le ha n hn).trans hv)
    rw [div_eq_mul_inv ρ]
    refine hasSum_le (fun k => ?_) (E.weight_tail ha n)
      (((hasSum_geometric_of_lt_one hρ.1 hρ.2).mul_left ρ).mul_left _)
    have hw0 := (E.headRange ha).1
    have hρ0 := hw0.trans_le hw
    have hv0 := E.v_pos ha n hn
    rw [add_comm k n, add_assoc n, ← pow_succ', div_mul_eq_mul_div, mul_comm (E.page.v a n)]
    gcongr
    · apply (E.head_decay ha n (k+1) hn).trans
      gcongr
    · linarith [Nat.cast_nonneg (α := ℝ) k]

end BSD.Common.EC

end OAI.NumberTheory.BirchSwinnertonDyer
