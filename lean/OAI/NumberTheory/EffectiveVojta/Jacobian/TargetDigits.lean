module

public import OAI.NumberTheory.EffectiveVojta.Jacobian.AugmentedDiscrepancy
public import OAI.NumberTheory.ABC.Rational.ProbesDigits
import OAI.NumberTheory.ABC.Witt.WeightsBasic
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

/-- Weight ignoring the digit base (`none`). -/
@[expose] public def away {ι : Type} (i : Option ι) : ℝ := i.elim 0 (fun _ => 1)

namespace Augmented

variable {B K H : ℝ} (a : Augmented B K H)

@[expose] public section

def size (i : Option a.ι) : ℝ := sizes H a.z₀ i

def len (i : a.ι) : ℕ := ⌊K * a.size (some i)⌋₊ + 1

/-- Indices for the signed digits and the base. -/
abbrev Axis := Option ((i : a.ι) × Fin (a.len i))

def code (i : Option a.ι) : MvPolynomial a.Axis ℤ :=
  i.elim (X none) (fun j => Digits.poly none (fun k => some ⟨j, k⟩))

def decode (x : a.Axis → ℤ) (i : Option a.ι) : ℤ := eval x (a.code i)

/-- The prescribed multiplier for the glued pair. -/
def mult : MvPolynomial a.Axis ℤ := X none ^ a.L * a.code (some a.d)

end

public lemma decode_none (x : a.Axis → ℤ) : a.decode x none = x none := eval_X ..

public lemma base_pos : (0 : ℝ) < a.z₀ none :=
  (Real.exp_pos _).trans_le a.base.1

public lemma away_code (i : Option a.ι) : Deg away 1 (a.code i) := by
  cases i with
  | none => exact Deg.X zero_le_one
  | some i =>
    simp only [code, Option.elim_some, Digits.poly]
    refine Deg.sum fun k _ => ?_
    rw [← add_zero (1 : ℝ)]
    refine (Deg.X le_rfl).mul (((Deg.X le_rfl).pow _).mono ?_)
    exact (mul_zero _).le

public lemma value_mult {x : a.Axis → ℤ} (hx : a.decode x = a.z₀) :
    |(eval x a.mult : ℝ)| = exp (a.T * H) := by
  rw [mult, map_mul, map_pow, eval_X, ← a.decode_none x, ← decode, hx]
  exact a.value

/-! ## Bounds -/

variable (g : Scale B K H)
include g

private lemma size_nonneg (i) : 0 ≤ a.size i := sizes_nonneg g.Hpos.le _ _

public lemma size_le (i) : a.size i ≤ B := sizes_le g.Hpos g.Bpos.le (a.small i)

/-- The logarithmic size of the product bounds the sum of the exponent `L`
and the nominal length for `d`. -/
public lemma size_L : a.L + K * a.size (some a.d) ≤ K * a.T := by
  have eq := a.value
  push_cast at eq
  have hn : (a.z₀ none : ℝ) ^ a.L * a.z₀ (some a.d) ≠ 0 :=
    abs_pos.mp (eq.symm ▸ Real.exp_pos _)
  have h := congrArg log eq
  rw [Real.log_abs, Real.log_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Real.log_pow, Real.log_exp] at h
  have hL := mul_le_mul_of_nonneg_left
    ((Real.le_log_iff_exp_le a.base_pos).mpr a.base.1) (Nat.cast_nonneg a.L)
  have hk := g.Kpos
  have hh := g.Hpos
  unfold size sizes
  field_simp at hL ⊢
  linear_combination hL + K * h

private lemma len_le (i) : a.len i ≤ K * a.size (some i) + 1 := by
  rw [len, Nat.cast_add_one]
  exact add_le_add (Nat.floor_le (mul_nonneg g.Kpos.le (a.size_nonneg g _))) le_rfl

private lemma step (i) : K * a.size i + 1 ≤ K * B + 1 :=
  add_le_add (mul_le_mul_of_nonneg_left (a.size_le g i) g.Kpos.le) le_rfl

private lemma len_le' (i) : a.len i ≤ K * B + 1 :=
  (a.len_le g i).trans (a.step g _)

public lemma degree_code (i) : (a.code i).totalDegree ≤ K * a.size i + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, totalDegree_X, Nat.cast_one]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le (a.size_nonneg g _))
  | some i => exact (Nat.cast_le.mpr (Digits.degree ..)).trans (a.len_le g i)

private lemma degree_code' (i) : (a.code i).totalDegree ≤ K * B + 1 :=
  (a.degree_code g i).trans (a.step g _)

private lemma norm_code (i) : ‖a.code i‖ ≤ K * B + 1 := by
  cases i with
  | none =>
    rw [code, Option.elim_none, norm_X]
    exact le_add_of_nonneg_left (mul_nonneg g.Kpos.le g.Bpos.le)
  | some i => exact (Digits.norm_le ..).trans (a.len_le' g i)

public lemma degree_mult : a.mult.totalDegree ≤ B ^ 3 * K := by
  rw [mult]
  refine (Nat.cast_le.mpr (totalDegree_mul ..)).trans ?_
  rw [totalDegree_X_pow, Nat.cast_add]
  refine (add_le_add le_rfl (a.degree_code g _)).trans ?_
  rw [← add_assoc]
  refine (add_le_add (a.size_L g) le_rfl).trans ?_
  scl only [a.hT', g.hB, g.oneK]

public lemma norm_mult : ‖a.mult‖ ≤ exp (exp^[2] K) := by
  refine (norm_mul_le ..).trans ((mul_le_mul (norm_pow_le ..) (a.norm_code g _)
    (norm_nonneg _) (by positivity)).trans ?_)
  rw [norm_X, one_pow, one_mul]
  change _ ≤ exp (exp (exp K))
  scl only [g.hB, g.BK]

public lemma card_axis : Fintype.card a.Axis ≤ exp^[2] K := by
  rw [Fintype.card_option, Fintype.card_sigma, Nat.cast_add_one, Nat.cast_sum]
  simp only [Fintype.card_fin]
  refine (add_le_add (Finset.sum_le_sum fun i _ => a.len_le' g i) le_rfl).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change _ ≤ exp (exp K)
  scl only [a.card, g.hB, g.BK]

/-! ## Target -/

omit g in
-- Assign the sign of the entry to each digit.
private lemma signed {z b : ℤ} {n : ℕ} (hb : 0 ≤ b) (h : |z| < b ^ n) :
    ∃ d : Fin n → ℤ, (∑ i, d i * b ^ i.val) = z ∧ ∀ i, |d i| ≤ b := by
  lift b to ℕ using hb
  have h' : z.natAbs < b ^ n := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Nat.cast_pow]
    exact h
  obtain ⟨c, hc⟩ := finFunctionFinEquiv.surjective (⟨z.natAbs, h'⟩ : Fin (b ^ n))
  refine ⟨fun i => z.sign * (c i).val, ?_, fun i => ?_⟩
  · have e : ∑ i, (c i).val * b ^ i.val = z.natAbs := by
      rw [← finFunctionFinEquiv_apply, hc]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Eq.trans ?_ (Int.sign_mul_natAbs _)
    rw [← e]
    push_cast
    rfl
  · have hi : ((c i).val : ℤ) ≤ b := by exact_mod_cast (c i).isLt.le
    rcases Int.sign_trichotomy z with h | h | h <;> simp [h, hi]

private lemma fits (i : a.ι) : |a.z₀ (some i)| < a.z₀ none ^ a.len i := by
  have h : K * a.size (some i) < a.len i := by
    rw [len, Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  rw [size, sizes, ← mul_div_assoc, div_lt_iff₀ g.Hpos, mul_comm K,
    ← lt_div_iff₀ g.Kpos, mul_div_assoc] at h
  rw [← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_pow]
  refine (Real.le_exp_log _).trans_lt ?_
  rw [Real.log_abs]
  refine (Real.exp_lt_exp.mpr h).trans_le ?_
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le a.base.1 _

public lemma target :
    ∃ x, a.decode x = a.z₀ ∧ ∀ j, |(x j : ℝ)| ≤ 2 * exp (H / K) := by
  have hb := a.base_pos.le
  choose d hd small using fun i => signed (by exact_mod_cast hb) (a.fits g i)
  let x : a.Axis → ℤ := fun v => v.elim (a.z₀ none) (fun p => d p.1 p.2)
  refine ⟨x, funext ?_, fun j => le_trans ?_ a.base.2⟩
  · rintro (_ | i)
    · exact a.decode_none x
    · simp only [decode, code, Option.elim_some, Digits.poly, map_sum, map_mul, map_pow, eval_X]
      exact hd i
  · rcases j with _ | ⟨i, k⟩
    · exact (abs_of_nonneg hb).le
    · exact_mod_cast small i k

/-! ## Lift -/

omit g in
private lemma eval_congr {σ : Type} {x y : σ → ℤ} {q : ℤ}
    (h : ∀ i, x i ≡ y i [ZMOD q]) (f : MvPolynomial σ ℤ) :
    eval x f ≡ eval y f [ZMOD q] := by
  induction f using MvPolynomial.induction_on with
  | C => rw [eval_C, eval_C]
  | add _ _ hf hg => rw [map_add, map_add]; exact hf.add hg
  | mul_X _ i hf => rw [map_mul, map_mul, eval_X, eval_X]; exact hf.mul (h i)

private def adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) : a.Axis → ℤ :=
  fun v => x v + v.elim 0 (fun p => if p.2.val = 0 then t p.1 else 0)

omit g in
private lemma decode_adjust (x : a.Axis → ℤ) (t : a.ι → ℤ) (i : a.ι) :
    a.decode (a.adjust x t) (some i) = a.decode x (some i) + t i := by
  have : NeZero (a.len i) := ⟨Nat.succ_ne_zero _⟩
  simp [decode, code, Digits.poly, adjust, add_mul, Finset.sum_add_distrib, ite_mul]

private lemma size_decode {x : a.Axis → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (i) :
    ‖a.decode x i‖ ≤ exp (exp K * J) := by
  have hj := zero_le_one.trans hJ
  refine (norm_eval_le_pow (Real.one_le_exp (by positivity)) hx _).trans ?_
  refine (mul_le_mul_of_nonneg_right (a.norm_code g i) (by positivity)).trans ?_
  scl only [a.degree_code' g i, hJ, g.hB, g.BK]

private lemma size_adjust {x : a.Axis → ℤ} {z : Option a.ι → ℤ} {J : ℝ} (hJ : 1 ≤ J)
    (hx : ∀ v, ‖x v‖ ≤ exp (K ^ 2 * J)) (hz : ∀ i, ‖z i‖ ≤ exp (K ^ 2 * J)) (v) :
    ‖a.adjust x (fun i => z (some i) - a.decode x (some i)) v‖ ≤ exp (exp^[2] K * J) := by
  have room : exp (K ^ 2 * J) + (exp (K ^ 2 * J) + exp (exp K * J)) ≤
      exp (exp (exp K) * J) := by
    scl only [hJ, g.hB, g.BK]
  refine (norm_add_le ..).trans (le_trans (add_le_add (hx v) ?_) room)
  rcases v with _ | ⟨i, j⟩
  · rw [Option.elim_none, norm_zero]
    positivity
  rw [Option.elim_some]
  split
  · exact (norm_sub_le ..).trans (add_le_add (hz _) (a.size_decode g hJ hx _))
  · rw [norm_zero]
    positivity

/-- Labels decoding to allowed augmented labels again enjoy the lift property. -/
public lemma lift_digits {x₀ : a.Axis → ℤ} (hx₀ : a.decode x₀ = a.z₀)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (he : ¬ (ℓ : ℤ) ∣ a.e) :
    ∃ y, a.label (a.decode y) ∧ (∀ v, (ℓ : ℤ) ^ a.s ∣ y v - x₀ v) ∧
      ∀ v, |(y v : ℝ)| ≤ exp (exp^[2] K * liftBound K H ℓ) := by
  obtain ⟨z, good, red, small⟩ := a.lift ℓ hℓ he
  rw [← hx₀] at red
  -- First lift digits by residues.
  let q := (ℓ : ℤ) ^ a.s
  let x : a.Axis → ℤ := fun v => v.elim (z none) (fun _ => x₀ v % q)
  have xb : x none ≡ x₀ none [ZMOD q] := by
    rw [← a.decode_none x₀]
    exact red none
  have hx (v) : x v ≡ x₀ v [ZMOD q] := by
    cases v
    · exact xb
    · exact Int.mod_modEq ..
  -- Then adjust the units digits to give exactly the prescribed augmented lift.
  let t (i) := z (some i) - a.decode x (some i)
  have ht (i) : t i ≡ 0 [ZMOD q] := by
    rw [← sub_self (a.decode x₀ (some i))]
    exact (red (some i)).sub (eval_congr hx _)
  have eq : a.decode (a.adjust x t) = z := by
    funext j
    cases j with
    | none => rw [decode_none, adjust, Option.elim_none, add_zero]; rfl
    | some i => rw [decode_adjust]; exact add_sub_cancel ..
  refine ⟨a.adjust x t, eq.symm ▸ good, ?_, ?_⟩
  · intro v
    apply Int.modEq_iff_dvd.mp
    symm
    rw [← add_zero (x₀ v)]
    refine (hx v).add ?_
    rcases v with _ | ⟨i, j⟩
    · rfl
    rw [Option.elim_some]
    split
    · exact ht i
    · rfl
  · intro v
    rw [← Int.norm_eq_abs]
    simp only [← Int.norm_eq_abs] at small
    apply a.size_adjust g (g.one_le_liftBound _) _ small
    rintro (_ | j)
    · exact small none
    · rw [Int.norm_eq_abs]
      exact g.abs_residue hℓ.pos ((a.hs'.trans g.BK).trans
        (le_self_pow₀ g.oneK (by decide))) _

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
