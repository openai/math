module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierDefs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Littlewood–Paley cutoffs

Smooth torus multipliers for use across the frequency estimates. `lpLow p` cuts to the
Euclidean ball through `2*p`, with symbol one through radius `p`. `lpBand p` is the difference
between two consecutive low passes, except at `p=1` where we include the low frequencies.
These sum to identity over `p=1,2,...` dyadic. We choose them with smooth square roots so
as to give both an ordinary and a quadratic partition of unity.

All radii here refer to the angular frequency in `V n`, whose default norm is the **max**
norm (write `eucl` for Euclidean). `p` denotes radius, not log radius; we allow it real,
but use low-pass cutoff properties only for positive radius.

Exposes `FOp`s and scalar operators (suffix `C`), exact telescoping identities on
all arrays, support and dilation of symbols, and basic bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {n : ℕ} {I : Type}

open scoped ContDiff ComplexConjugate

/-- Euclidean norm. -/
def eucl (ξ : V n) : ℝ := Real.sqrt (∑ i, (ξ i) ^ 2)

theorem eucl_nonneg (ξ : V n) : 0 ≤ eucl ξ := Real.sqrt_nonneg _

theorem eucl_sq (ξ : V n) : eucl ξ ^ 2 = ∑ i, (ξ i) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem brk_sq_eucl (ξ : V n) : brk ξ ^ 2 = 1 + eucl ξ ^ 2 := by
  rw [eucl_sq, brk, Real.sq_sqrt (by positivity)]

theorem eucl_le_brk (ξ : V n) : eucl ξ ≤ brk ξ :=
  le_of_sq_le_sq (by rw [brk_sq_eucl]; exact le_add_of_nonneg_left zero_le_one) (brk_pos ξ).le

theorem brk_le_one_add_eucl (ξ : V n) : brk ξ ≤ 1 + eucl ξ :=
  le_of_sq_le_sq (by
    rw [brk_sq_eucl, add_sq]
    linarith only [eucl_nonneg ξ]) (add_nonneg zero_le_one (eucl_nonneg ξ))

theorem norm_le_eucl (ξ : V n) : ‖ξ‖ ≤ eucl ξ := by
  rw [pi_norm_le_iff_of_nonneg (eucl_nonneg ξ)]
  intro i
  apply le_of_sq_le_sq _ (eucl_nonneg ξ)
  rw [Real.norm_eq_abs, sq_abs, eucl_sq]
  exact Finset.single_le_sum (f := fun i => (ξ i)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem eucl_neg (ξ : V n) : eucl (-ξ) = eucl ξ := by
  simp only [eucl, Pi.neg_apply, neg_sq]

theorem eucl_smul (a : ℝ) (ξ : V n) : eucl (a • ξ) = |a| * eucl ξ := by
  simp only [eucl, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

/-! ## Symbols -/

/-- Angle varying from zero to π/2 over the transition annulus. -/
def lpAngle (p : ℝ) (ξ : V n) : ℝ :=
  (Real.pi / 2) * Real.smoothTransition ((eucl (p⁻¹ • ξ) ^ 2 - 1) / 3)

def lpLowRoot (p : ℝ) (ξ : V n) : ℝ :=
  Real.cos (lpAngle p ξ)

/-- Mother function of the square root of the band-pass multiplier. -/
def lpMother (ξ : V n) : ℝ :=
  lpLowRoot 1 ξ * Real.sin (lpAngle 1 ((2 : ℝ) • ξ))

def lpBandRoot (p : ℝ) (ξ : V n) : ℝ :=
  (if p = 1 then lpLowRoot 1 else lpMother) (p⁻¹ • ξ)

def lpLowSym (p : ℝ) (ξ : V n) : ℝ := lpLowRoot p ξ ^ 2

def lpBandSym (p : ℝ) (ξ : V n) : ℝ := lpBandRoot p ξ ^ 2

section Properties
variable (p : ℝ) (ξ : V n)

theorem lpAngle_dilate : lpAngle p ξ = lpAngle 1 (p⁻¹ • ξ) := by
  unfold lpAngle
  rw [inv_one, one_smul]

theorem lpLowRoot_dilate : lpLowRoot p ξ = lpLowRoot 1 (p⁻¹ • ξ) :=
  congrArg Real.cos (lpAngle_dilate p ξ)

theorem lpLowSym_dilate : lpLowSym p ξ = lpLowSym 1 (p⁻¹ • ξ) :=
  congrArg (· ^ 2) (lpLowRoot_dilate p ξ)

theorem lpAngle_neg : lpAngle p (-ξ) = lpAngle p ξ := by
  unfold lpAngle
  rw [smul_neg, eucl_neg]

theorem lpLowRoot_neg : lpLowRoot p (-ξ) = lpLowRoot p ξ :=
  congrArg Real.cos (lpAngle_neg p ξ)

theorem lpLowSym_neg : lpLowSym p (-ξ) = lpLowSym p ξ :=
  congrArg (· ^ 2) (lpLowRoot_neg p ξ)

theorem lpMother_neg : lpMother (-ξ) = lpMother ξ := by
  unfold lpMother
  rw [lpLowRoot_neg, smul_neg, lpAngle_neg]

theorem lpBandRoot_neg : lpBandRoot p (-ξ) = lpBandRoot p ξ := by
  unfold lpBandRoot
  rw [smul_neg]
  split
  · exact lpLowRoot_neg ..
  · exact lpMother_neg ..

theorem lpBandSym_neg : lpBandSym p (-ξ) = lpBandSym p ξ :=
  congrArg (· ^ 2) (lpBandRoot_neg p ξ)

theorem contDiff_lpAngle : ContDiff ℝ ∞ (lpAngle (n := n) p) := by
  refine contDiff_const.mul (Real.smoothTransition.contDiff.comp ?_)
  simp only [eucl_sq]
  fun_prop

theorem contDiff_lpLowRoot : ContDiff ℝ ∞ (lpLowRoot (n := n) p) :=
  (contDiff_lpAngle p).cos

theorem contDiff_lpMother : ContDiff ℝ ∞ (lpMother (n := n)) :=
  (contDiff_lpLowRoot 1).mul ((contDiff_lpAngle 1).sin.comp (by fun_prop))

theorem contDiff_lpBandRoot : ContDiff ℝ ∞ (lpBandRoot (n := n) p) := by
  unfold lpBandRoot
  split
  · exact (contDiff_lpLowRoot 1).comp (by fun_prop)
  · exact contDiff_lpMother.comp (by fun_prop)

theorem contDiff_lpLowSym : ContDiff ℝ ∞ (lpLowSym (n := n) p) :=
  (contDiff_lpLowRoot p).pow 2

theorem contDiff_lpBandSym : ContDiff ℝ ∞ (lpBandSym (n := n) p) :=
  (contDiff_lpBandRoot p).pow 2

variable {ξ}

theorem lpAngle_one_small (h : eucl ξ ≤ 1) : lpAngle 1 ξ = 0 := by
  unfold lpAngle
  rw [inv_one, one_smul, Real.smoothTransition.zero_of_nonpos, mul_zero]
  linarith only [pow_le_pow_left₀ (eucl_nonneg ξ) h 2]

theorem lpAngle_one_large (h : 2 ≤ eucl ξ) : lpAngle 1 ξ = Real.pi / 2 := by
  unfold lpAngle
  rw [inv_one, one_smul, Real.smoothTransition.one_of_one_le, mul_one]
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

attribute [irreducible] lpAngle

theorem lpLowSym_one_small (h : eucl ξ ≤ 1) : lpLowSym 1 ξ = 1 := by
  rw [lpLowSym, lpLowRoot, lpAngle_one_small h, Real.cos_zero, one_pow]

theorem lpLowSym_one_large (h : 2 ≤ eucl ξ) : lpLowSym 1 ξ = 0 := by
  rw [lpLowSym, lpLowRoot, lpAngle_one_large h, Real.cos_pi_div_two, sq, mul_zero]

variable (ξ)

theorem lpMother_sq :
    lpMother ξ ^ 2 = lpLowSym 1 ξ - lpLowSym 1 ((2 : ℝ) • ξ) := by
  rw [lpMother, mul_pow, ← lpLowSym]
  rcases le_total (eucl ξ) 1 with h | h
  · rw [lpLowSym_one_small h, one_mul]
    exact eq_sub_of_add_eq (Real.sin_sq_add_cos_sq _)
  · have h' : 2 ≤ eucl ((2 : ℝ) • ξ) := by
      rw [eucl_smul, abs_of_pos (by norm_num)]
      exact le_mul_of_one_le_right (by norm_num) h
    rw [lpLowSym_one_large h', lpAngle_one_large h', Real.sin_pi_div_two, one_pow,
      mul_one, sub_zero]

theorem lpBandSym_one : lpBandSym 1 ξ = lpLowSym 1 ξ := by
  rw [lpBandSym, lpBandRoot, ite_eq_left rfl, inv_one, one_smul, lpLowSym]

theorem lpBandSym_sub {p : ℝ} (hp : p ≠ 1) :
    lpBandSym p ξ = lpLowSym p ξ - lpLowSym (p / 2) ξ := by
  rw [lpBandSym, lpBandRoot, ite_eq_right hp, lpMother_sq,
    lpLowSym_dilate p, lpLowSym_dilate (p / 2), smul_smul, inv_div, div_eq_mul_inv]

theorem lpLowSym_nonneg : 0 ≤ lpLowSym p ξ := sq_nonneg _

theorem lpBandSym_nonneg : 0 ≤ lpBandSym p ξ := sq_nonneg _

theorem lpLowSym_le_one : lpLowSym p ξ ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (Real.abs_cos_le_one _)

theorem lpBandSym_le_low : lpBandSym p ξ ≤ lpLowSym p ξ := by
  by_cases h : p = 1
  · rw [h, lpBandSym_one]
  · rw [lpBandSym_sub ξ h]
    exact sub_le_self _ (lpLowSym_nonneg ..)

theorem lpBandSym_le_one : lpBandSym p ξ ≤ 1 :=
  (lpBandSym_le_low ..).trans (lpLowSym_le_one ..)

variable {p ξ}

theorem lpLowSym_eq_one (hp : 0 < p) (h : eucl ξ ≤ p) : lpLowSym p ξ = 1 := by
  rw [lpLowSym_dilate]
  apply lpLowSym_one_small
  rw [eucl_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one]
  exact h

theorem lpLowSym_eq_zero (hp : 0 < p) (h : 2 * p ≤ eucl ξ) : lpLowSym p ξ = 0 := by
  rw [lpLowSym_dilate]
  apply lpLowSym_one_large
  rw [eucl_smul, abs_of_pos (inv_pos.mpr hp), le_inv_mul_iff₀ hp, mul_comm]
  exact h

theorem lpLowSym_support (hp : 0 < p) (h : lpLowSym p ξ ≠ 0) : eucl ξ < 2 * p :=
  lt_of_not_ge fun hg => h (lpLowSym_eq_zero hp hg)

theorem lpBandSym_support (hp : 0 < p) (h : lpBandSym p ξ ≠ 0) :
    eucl ξ < 2 * p ∧ (p ≠ 1 → p / 2 < eucl ξ) := by
  refine ⟨lpLowSym_support hp ?_, fun hp' => lt_of_not_ge fun hξ => ?_⟩
  · exact (((lpBandSym_nonneg p ξ).lt_of_ne (Ne.symm h)).trans_le (lpBandSym_le_low ..)).ne'
  · apply h
    rw [lpBandSym_sub ξ hp', lpLowSym_eq_one (half_pos hp) hξ,
      lpLowSym_eq_one hp (hξ.trans (half_le_self hp.le)), sub_self]

theorem lpBandSym_brk (hp : 1 ≤ p) (h : lpBandSym p ξ ≠ 0) :
    brk ξ ∈ Set.Icc (p / 2) (3 * p) := by
  obtain ⟨h1, h2⟩ := lpBandSym_support (zero_lt_one.trans_le hp) h
  constructor
  · by_cases e : p = 1
    · rw [e]
      apply le_of_sq_le_sq _ (brk_pos _).le
      rw [brk_sq_eucl]
      linarith only [sq_nonneg (eucl ξ)]
    · exact (h2 e).le.trans (eucl_le_brk ξ)
  · exact (brk_le_one_add_eucl ξ).trans (by linarith only [h1, hp])

theorem lpBandSym_sum (j : ℕ) (ξ : V n) :
    ∑ i ∈ Finset.range (j + 1), lpBandSym (2 ^ i) ξ = lpLowSym (2 ^ j) ξ := by
  induction j with
  | zero => simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      pow_zero, zero_add] using lpBandSym_one ξ
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, lpBandSym_sub ξ, pow_succ,
      mul_div_cancel_right₀ _ (by norm_num), add_sub_cancel]
    exact (one_lt_pow₀ (by norm_num) (by omega)).ne'

end Properties

attribute [irreducible] lpLowSym lpBandSym

/-! ## Fourier multipliers -/

def lpLow (p : ℝ) : FOp n I I :=
  diagOp fun k => ↑(lpLowSym p (freq k.1))

def lpBand (p : ℝ) : FOp n I I :=
  diagOp fun k => ↑(lpBandSym p (freq k.1))

def lpLowC (p : ℝ) : Op (Λ n) (Λ n) :=
  diagOp fun k => ↑(lpLowSym p (freq k))

def lpBandC (p : ℝ) : Op (Λ n) (Λ n) :=
  diagOp fun k => ↑(lpBandSym p (freq k))

section
variable (p : ℝ) (x : FSeq n I) (y : Arr (Λ n))

theorem lpLow_apply (k : Λ n × I) : lpLow p x k = ↑(lpLowSym p (freq k.1)) * x k :=
  rfl

theorem lpBand_apply (k : Λ n × I) : lpBand p x k = ↑(lpBandSym p (freq k.1)) * x k :=
  rfl

theorem lpLowC_apply (k : Λ n) : lpLowC p y k = ↑(lpLowSym p (freq k)) * y k :=
  rfl

theorem lpBandC_apply (k : Λ n) : lpBandC p y k = ↑(lpBandSym p (freq k)) * y k :=
  rfl

theorem pr_lpLow (i : I) : pr i (lpLow p x) = lpLowC p (pr i x) := rfl

theorem pr_lpBand (i : I) : pr i (lpBand p x) = lpBandC p (pr i x) := rfl

private theorem freq_neg_lp (k : Λ n) : freq (-k) = -freq k := by
  funext i
  simp only [freq, Pi.neg_apply, Int.cast_neg, mul_neg]

theorem flipConj_lpLowC : flipConj (lpLowC p y) = lpLowC p (flipConj y) := by
  funext k
  rw [lpLowC_apply]
  change conj (lpLowC p y (-k)) = _
  rw [lpLowC_apply, freq_neg_lp, lpLowSym_neg, map_mul, Complex.conj_ofReal]
  rfl

theorem flipConj_lpBandC : flipConj (lpBandC p y) = lpBandC p (flipConj y) := by
  funext k
  rw [lpBandC_apply]
  change conj (lpBandC p y (-k)) = _
  rw [lpBandC_apply, freq_neg_lp, lpBandSym_neg, map_mul, Complex.conj_ofReal]
  rfl

theorem vflipConj_lpLow : vflipConj (lpLow p x) = lpLow p (vflipConj x) :=
  funext fun k => congrFun (flipConj_lpLowC p (pr k.2 x)) k.1

theorem vflipConj_lpBand : vflipConj (lpBand p x) = lpBand p (vflipConj x) :=
  funext fun k => congrFun (flipConj_lpBandC p (pr k.2 x)) k.1

variable (n I)

theorem lpBand_one : lpBand 1 = (lpLow 1 : FOp n I I) := by
  unfold lpBand lpLow
  simp_rw [lpBandSym_one]

theorem lpBandC_one : lpBandC 1 = (lpLowC 1 : Op (Λ n) (Λ n)) := by
  unfold lpBandC lpLowC
  simp_rw [lpBandSym_one]

theorem lpBand_sum (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), lpBand (2 ^ i) = (lpLow (2 ^ j) : FOp n I I) := by
  unfold lpBand lpLow
  rw [← map_sum]
  congr 1
  funext k
  rw [Finset.sum_apply, ← Complex.ofReal_sum, lpBandSym_sum]

theorem lpBandC_sum (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), lpBandC (2 ^ i) = (lpLowC (2 ^ j) : Op (Λ n) (Λ n)) := by
  unfold lpBandC lpLowC
  rw [← map_sum]
  congr 1
  funext k
  rw [Finset.sum_apply, ← Complex.ofReal_sum, lpBandSym_sum]

end

/-! ### Contraction at any fixed weight -/

private theorem bd_diag_lp (w : Wt I) (a : I → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) :
    Bd w w (diagOp fun i => ↑(a i)) 1 := by
  constructor
  · exact zero_le_one
  intro y r hy
  rw [one_mul]
  refine ⟨hy.nonneg, fun s => le_trans (Finset.sum_le_sum ?_) (hy.bound s)⟩
  intro i _
  have hw := (w.pos i).le
  refine pow_le_pow_left₀ (mul_nonneg hw (norm_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ hw) _
  change ‖(a i : ℂ) * y i‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha' i)

theorem lpLow_bd (p : ℝ) (w : Wt (Λ n × I)) : Bd w w (lpLow p) 1 :=
  bd_diag_lp w _ (fun _ => lpLowSym_nonneg ..) fun _ => lpLowSym_le_one ..

theorem lpBand_bd (p : ℝ) (w : Wt (Λ n × I)) : Bd w w (lpBand p) 1 :=
  bd_diag_lp w _ (fun _ => lpBandSym_nonneg ..) fun _ => lpBandSym_le_one ..

theorem lpLowC_bd (p : ℝ) (w : Wt (Λ n)) : Bd w w (lpLowC p) 1 :=
  bd_diag_lp w _ (fun _ => lpLowSym_nonneg ..) fun _ => lpLowSym_le_one ..

theorem lpBandC_bd (p : ℝ) (w : Wt (Λ n)) : Bd w w (lpBandC p) 1 :=
  bd_diag_lp w _ (fun _ => lpBandSym_nonneg ..) fun _ => lpBandSym_le_one ..

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
