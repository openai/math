module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box.Panel

/-!
# Suppressing omitted poles

Quantitative tail argument in the dual of the prior. Works with a point
or a segment prior.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box

open Real Set Kernel
open Complex (I)

namespace Panel

variable {ι : Type} (p : Panel ι)

structure Span (M : ℕ) (L : ℝ) : Prop extends p.Form where
  L1 : 1 ≤ L
  short : p.w ≤ log p.b
  window : 10^4 * ((M:ℝ)+1) * (L + log p.b) ≤ p.b*p.h
  room : 10^4 * ((M:ℝ)+1) * L ≤ p.lo*p.d

structure Weight (M : ℕ) (L : ℝ) (r : ℂ → ℝ) : Prop where
  pos : ∀ z, 0 < r z
  bound : ∀ z, r z ≤ (2 + ‖p.offset z‖)^M
  near : ∀ z, ‖p.offset z‖ ≤ p.b/2 → p.θ + z.re ≤ 0 →
    r z ≤ exp (2*((M:ℝ)+1)*L - p.lo*(p.θ + z.re)/2)


namespace Span

variable {p} {M : ℕ} {L : ℝ} (e : Span p M L)
include e

theorem logb : 1 ≤ log p.b := e.toForm.w1.trans e.short

theorem bh : 1000 ≤ p.b*p.h := by
  have k : 1000 ≤ (10:ℝ)^4 * ((M:ℝ)+1) :=
    by linarith [show (0:ℝ) ≤ M by positivity]
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 1000)
    (show 1 ≤ L + log p.b by linarith [e.L1,e.logb])).trans
      ((mul_le_mul_of_nonneg_right k (by linarith [e.L1,e.logb])).trans e.window)

theorem wd : 1 ≤ p.w*p.d := by
  calc
    _ ≤ 10^4 * ((M:ℝ)+1) * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by norm_num) (by simp)) e.L1
    _ ≤ p.lo*p.d := e.room
    _ ≤ _ := mul_le_mul_of_nonneg_right e.toForm.ok e.depth.le

theorem test [Fintype ι] [DecidableEq ι] (P : Mask ι) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    Test p.region (Fintype.card ι * p.cost) (fun z => (ζ * P.peek (p.sample z)).re) :=
  e.toForm.test e.wd P hζ

variable {r : ℂ → ℝ}

private theorem near (hr : p.Weight M L r) {z : ℂ}
    (hz : ‖p.offset z‖ ≤ p.b/2) (hx : p.θ + z.re ≤ -(p.d/2)) (i j : ι) :
    ‖p.raw (p.offset z) i j‖ * r z ≤ exp (-6*L)/p.b := by
  have xn : p.θ + z.re ≤ 0 := by linarith [e.depth]
  have c : (10:ℝ)^5 ≤ exp 20 := by
    rw [show (20:ℝ) = (20:ℕ)*1 by norm_num, exp_nat_mul]
    exact (show (10:ℝ)^5 ≤ 2^20 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _)
  have bp := e.toForm.bpos
  grw [hr.near z hz xn, e.toForm.raw_bound]
  rw [offset_re]
  grw [e.toForm.loss_near xn, c]
  rw [← mul_div_assoc, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) bp.le
  have ml : L ≤ ((M:ℝ)+1)*L := le_mul_of_one_le_left (by linarith [e.L1]) (by simp)
  linarith [e.L1, e.room, mul_le_mul_of_nonneg_left hx e.toForm.lp.le]

private theorem many :
    60*((M:ℝ)+1)*(L+log p.b) ≤ layers p.b p.h := by
  have ml : 1 ≤ ((M:ℝ)+1)*(L+log p.b) :=
    one_le_mul_of_one_le_of_one_le (by simp) (by linarith [e.L1, e.logb])
  linarith [le_layers p.b p.h, e.window]


private theorem tail_power (s : ℝ) (hs : p.b/2 ≤ s) :
    (p.b / (16*s))^layers p.b p.h * (2+s)^M ≤
      exp (- (layers p.b p.h : ℝ)) * p.b^M := by
  have bp := e.toForm.bpos
  have sp : 0 < s := by linarith
  have h₁ : exp 1 * (p.b / (16*s)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    grw [exp_one_lt_three.le]
    linarith
  have h₂ : exp 1 * (p.b / (16*s)) * (2+s) ≤ p.b := by
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [mul_comm _ p.b, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ bp.le
    grw [exp_one_lt_three.le]
    linarith [e.b1]
  have depth : M ≤ layers p.b p.h := by
    have ml : (M:ℝ)+1 ≤ ((M:ℝ)+1)*(L+log p.b) :=
      le_mul_of_one_le_right (by positivity) (by linarith [e.L1,e.logb])
    have mp : (0:ℝ) ≤ M := by positivity
    exact_mod_cast (show (M:ℝ) ≤ layers p.b p.h by linarith [e.many])
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _), ← mul_one ((layers p.b p.h : ℕ) : ℝ), exp_nat_mul, ← mul_assoc, ← mul_pow]
  grw [pow_le_pow_of_le_one (by positivity) h₁ depth]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h₂ _


private theorem far (hr : p.Weight M L r) {z : ℂ}
    (ha : z.re ≤ p.a) (hz : p.b/2 ≤ ‖p.offset z‖) (i j : ι) :
    ‖p.raw (p.offset z) i j‖ * r z ≤ exp (-6*L)/p.b := by
  have bp := e.toForm.bpos
  have hp := e.toForm.hp
  have loss : p.loss z.re i j ≤ log p.b :=
    (e.toForm.loss_le e.right ha i j).trans
      ((mul_le_of_le_one_right e.toForm.wp.le e.cap).trans e.short)
  have small : p.h ≤ log p.b := by
    obtain ⟨l,h⟩ := e.clock i j
    linarith [e.short,e.low]
  grw [hr.bound, e.toForm.raw_tail (by linarith [e.bh]) _ hz]
  rw [offset_re, mul_assoc]
  grw [e.tail_power _ hz, exp_one_gt_two.le,
    show p.h ≤ exp (log p.b) by linarith [add_one_le_exp (log p.b)]]
  rw [le_div_iff₀ bp, show p.b^M = exp (M*log p.b) by rw [exp_nat_mul, exp_log bp]]
  conv_lhs => arg 2; rw [← exp_log bp]
  simp only [← exp_add, exp_le_exp]
  have ml : 0 ≤ M*L := mul_nonneg (by positivity) (by linarith [e.L1])
  have mb : 0 ≤ M*log p.b := mul_nonneg (by positivity) (by linarith [e.logb])
  linarith [e.L1,e.logb,e.many]

theorem suppression (hr : p.Weight M L r) {z : ℂ} (ha : z.re ≤ p.a)
    (ht : p.taper z ≠ 1) (i j : ι) :
    ‖p.raw (p.offset z) i j‖ * r z ≤ exp (-6*L)/p.b := by
  rcases le_total (p.b/2) ‖p.offset z‖ with h | h
  · exact e.far hr ha h i j
  · refine e.near hr h (le_of_not_gt fun g => ht ?_) i j
    apply shade_one e.toForm.bpos e.depth h
    rw [offset_re]
    exact g.le

variable [Fintype ι] [DecidableEq ι]

private theorem taper_cost (P : Mask ι) (hr : p.Weight M L r) {z : ℂ}
    (ha : z.re ≤ p.a) :
    ‖P.peek (p.raw (p.offset z)) - P.peek (p.sample z)‖ ≤
      Fintype.card ι * (exp (-6*L)/p.b / r z) := by
  rw [e.toForm.sample_eq ha, map_smul, smul_eq_mul, ← one_sub_mul, norm_mul]
  by_cases ht : p.taper z = 1
  · have := hr.pos z
    have := e.toForm.bpos
    rw [ht, Complex.ofReal_one, sub_self, norm_zero, zero_mul]
    positivity
  have mem : p.taper z ∈ Icc 0 1 := shade_mem ..
  have le : ‖1 - (p.taper z : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr mem.2)]
    linarith [mem.1]
  refine (mul_le_of_le_one_left (norm_nonneg _) le).trans ?_
  exact P.rank_bound _ _ (p.raw_rank _) (fun i j =>
    (le_div_iff₀ (hr.pos z)).mpr (e.suppression hr ha ht i j))

/-- Cost of tapering the spectral matrix, in dual form. -/
theorem sense (P : Mask ι) (m : ℂ → ℝ) (A : Mat ι)
    (left : ∀ z, m z ≠ 0 → z.re ≤ p.a)
    (hr : p.Weight M L r)
    (mass : ∃ s ≤ p.b * exp L, HasSum (fun z => |m z| / r z) s)
    (play : ∀ i j, HasSum (fun z => m z * p.raw (p.offset z) i j) (A i j)) :
    Summable (fun z => (m z : ℂ) * P.peek (p.sample z)) ∧
    ‖(∑' z, (m z : ℂ) * P.peek (p.sample z)) - P.peek A‖ ≤
      Fintype.card ι * exp (-5*L) := by
  obtain ⟨s,hs,sum⟩ := mass
  let D := Fintype.card ι * (exp (-6*L)/p.b)
  let a z := (m z : ℂ) * P.peek (p.raw (p.offset z))
  let b z := (m z : ℂ) * P.peek (p.sample z)
  have sa : HasSum a (P.peek A) := P.peek_hasSum_mul (A := fun z => p.raw (p.offset z)) play
  have bound (z) : ‖a z - b z‖ ≤ |m z| / r z * D := by
    by_cases hz : m z = 0
    · simp [a,b,hz]
    dsimp [a,b]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    grw [e.taper_cost P hr (left z hz)]
    exact le_of_eq (by unfold D; ring)
  have sb : Summable b := by
    have h : Summable (a - b) :=
      (sum.mul_right D).summable.of_norm_bounded bound
    exact sub_sub_cancel a b ▸ sa.summable.sub h
  refine ⟨sb, ?_⟩
  rw [norm_sub_rev]
  refine ((sa.sub sb.hasSum).norm_le_of_bounded (sum.mul_right D) bound).trans ?_
  have bp := e.toForm.bpos
  refine (mul_le_mul_of_nonneg_right hs (by unfold D; positivity)).trans ?_
  rw [show -5*L = L + -6*L by ring, exp_add]
  unfold D
  apply le_of_eq
  field_simp

end Span
end Panel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Box
