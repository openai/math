module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
Lambert series and cotangent expansion.
-/

@[expose] public noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter UpperHalfPlane
open scoped Topology Real ComplexConjugate ModularForm MatrixGroups
attribute [local instance] seven_prime
open Function.Periodic

abbrev F7 := ZMod 7

def X : F7 →*₀ ℂ where
  toFun a := quadraticChar F7 a
  map_zero' := by simp
  map_one' := by simp
  map_mul' _ _ := by rw [map_mul]; push_cast; rfl

lemma X_apply (a : F7) : X a = quadraticChar F7 a := rfl

lemma X_sq {a : F7} (ha : a ≠ 0) : X a ^ 2 = 1 := by
  rw [X_apply]
  exact_mod_cast quadraticChar_sq_one ha

lemma X_bound (a : F7) : ‖X a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  rw [X_apply]
  rcases quadraticChar_dichotomy ha with h|h <;> simp [h]

def sigma (n : ℕ) : ℂ := ∑ d ∈ n.divisors, X d

@[simp] lemma sigma_zero : sigma 0 = 0 := by simp [sigma]

lemma count_pos (n : ℕ+) : normCount n = 2 * sigma n :=
  _root_.ite_eq_right n.pos.ne'

@[simp] lemma count_zero : normCount 0 = 1 := _root_.ite_eq_left rfl

/-- Grouping by product. -/
lemma bunch (n : ℕ+) :
    HasSum (fun i : {i : ℕ+ × ℕ+ // i.1 * i.2 = n} => X (i.val.1.val)) (sigma n) := by
  refine TwistMoment.hasSum_div n (fun a => X a)
    (fun i : {i : ℕ+ × ℕ+ // i.1 * i.2 = n} => i.val.1) ?_ ?_ ?_
  · rintro ⟨⟨a,b⟩, h⟩ ⟨⟨c,d⟩, hc⟩ ha
    change a = c at ha
    subst c
    have hbd := mul_left_cancel (h.trans hc.symm)
    change b = d at hbd
    subst d
    rfl
  · exact fun i => ⟨_,i.property.symm⟩
  · rintro a ⟨b,h⟩
    exact ⟨⟨(a,b),h.symm⟩,rfl⟩

def ripple (n : ℕ) (z : ℍ) : ℂ :=
  ∑' k : ℕ+, 2 * X n * qParam 1 z ^ (n * k)

@[simp] lemma ripple_zero (z : ℍ) : ripple 0 z = 0 := by simp [ripple]

lemma ripple_sum (z : ℍ) : HasSum (fun n : ℕ+ => ripple n z) (theta z - 1) := by
  let q := qParam 1 z
  have hq : ‖q‖ < 1 := by simpa [q] using norm_qParam_lt_one 1 z
  let f (i : ℕ+ × ℕ+) := 2 * X i.1.val * q ^ (i.1.val * i.2.val)
  have hs : Summable f := by
    have h : Summable (fun i : ℕ+ × ℕ+ => q ^ (i.1.val * i.2.val)) := by
      simpa using summable_prod_mul_pow 0 hq
    apply (h.norm.mul_left (‖(2:ℂ)‖)).of_norm_bounded
    intro i
    unfold f
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (X_bound _)) (norm_nonneg _)
  let g (n : ℕ) := normCount n * q ^ n
  have h : HasSum (fun n : ℕ+ => g n) (∑' i, f i) := by
    refine TwistMoment.collect hs.hasSum (fun i => i.1 * i.2) fun n => ?_
    rw [show g n = _ from congrArg (· * _) (count_pos n)]
    refine (((bunch n).mul_left 2).mul_right _).congr_fun (fun i => ?_)
    change f i.val = _
    unfold f
    rw [← PNat.mul_coe, i.property]
  have e : theta z = _ := (hasSum_pnat_iff.mp h).tsum_eq
  rw [e, show g 0 = 1 by simp [g], add_sub_cancel_right]
  exact hs.hasSum.prod_fiberwise fun n => (hs.prod_factor n).hasSum

/-! ## Symmetric cotangent expansion -/

def Twin (f : ℤ → ℂ) (b : ℂ) : Prop :=
  HasSum (fun n : ℕ => f (-((n:ℤ)+1)) + f ((n:ℤ)+1)) (b - f 0)

variable {f : ℤ → ℂ} {b : ℂ}

lemma Twin.negate (h : Twin f b) : Twin (fun n => f (-n)) b := by
  simpa [Twin, add_comm] using h

lemma Twin.mul_left (h : Twin f b) (c : ℂ) : Twin (fun n => c * f n) (c * b) := by
  unfold Twin at *
  simpa only [mul_sub,mul_add] using h.mul_left c

lemma twin_sum {ι : Type} [Fintype ι] {f : ι → ℤ → ℂ} {b : ι → ℂ}
    (h : ∀ i, Twin (f i) (b i)) :
    Twin (fun n => ∑ i, f i n) (∑ i, b i) := by
  unfold Twin at *
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact hasSum_sum fun i _ => h i

lemma twin_of_sum (h : HasSum f b) : Twin f b := by
  unfold Twin
  simpa [add_comm] using (hasSum_nat_add_iff' 1).mpr h.nat_add_neg

lemma Twin.hasSum (h : Twin f b) (hs : Summable f) : HasSum f b := by
  rw [show b = _ from sub_left_inj.mp (HasSum.unique h (twin_of_sum hs.hasSum))]
  exact hs.hasSum

private lemma twin_cot (z : ℍ) :
    Twin (fun n => 1 / ((z:ℂ) + n)) (π * (π * (z:ℂ)).cot) := by
  have hz : (z:ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n,hn⟩
    exact z.im_pos.ne (by simpa using congrArg Complex.im hn)
  unfold Twin
  push_cast
  rw [add_zero,cot_series_rep' hz]
  exact (summable_cotTerm hz).hasSum

lemma twin_ripple (n : ℕ) (z : ℍ) :
    Twin (fun l => X n / ((n:ℂ) * z + l))
      (-π * Complex.I * (X n + ripple n z)) := by
  rcases n.eq_zero_or_pos with hn|hn
  · subst n; simp; exact twin_of_sum hasSum_zero
  let w : ℍ := ⟨(n:ℂ)*z, by simpa using mul_pos (show (0:ℝ) < n by positivity) z.im_pos⟩
  let q := qParam 1 z
  let r := Complex.exp (2 * π * Complex.I * w)
  have e : r = q ^ n := by
    unfold r q qParam
    rw [← Complex.exp_nat_mul]
    congr 1
    change _ * ((n:ℂ)*z) = _
    push_cast
    ring
  have h : HasSum (fun k : ℕ => 2 * X n * r ^ k)
      (2 * X n * ∑' k : ℕ, r ^ k) :=
    (summable_geometric_of_norm_lt_one (norm_exp_two_pi_I_lt_one w)).hasSum.mul_left _
  have hr : ripple n z = 2 * X n * (∑' k : ℕ, r ^ k) - 2 * X n := by
    unfold ripple
    simp_rw [pow_mul, show qParam 1 z ^ n = r from e.symm]
    apply HasSum.tsum_eq
    apply (hasSum_pnat_iff (f := fun k => 2 * X n * r ^ k)).mpr
    simpa using h
  have ht := (twin_cot w).mul_left (X n)
  rw [pi_mul_cot_pi_q_exp] at ht
  rw [hr]
  simp only [← mul_div_assoc, mul_one] at ht
  convert ht using 1
  unfold r
  ring

lemma X_neg_one : X (-1) = -1 := by
  have h : ¬ IsSquare (-1 : F7) := by
    change ¬ ∃ a : ZMod 7, -1 = a * a
    decide
  rw [X_apply, quadraticChar_neg_one_iff_not_isSquare.mpr h]
  norm_num

lemma X_neg (a : F7) : X (-a) = -X a := by rw [← neg_one_mul a, map_mul, X_neg_one, neg_one_mul]

lemma X_two : X 2 = 1 := by
  rw [show (2 : F7) = 3^2 by decide, map_pow, X_sq (by decide)]

lemma X_test (a : F7) :
    X a = if a = 0 then 0 else if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1 := by
  have h : X 4 = 1 := by
    rw [show (4 : F7) = 2^2 by decide, map_pow, X_two, one_pow]
  have hc : ∀ a : F7, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = -1 ∨ a = -2 ∨ a = -4 := by decide
  rcases hc a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [X_neg, map_one, map_zero, X_two,h] <;>
    first | rw [_root_.ite_eq_left (by decide)] | rw [_root_.ite_eq_right (by decide),_root_.ite_eq_left (by decide)] |
      rw [_root_.ite_eq_right (by decide),_root_.ite_eq_right (by decide)]

lemma twin_int (n : ℤ) (z : ℍ) :
    Twin (fun l => X n / ((n:ℂ) * z + l))
      (-π * Complex.I * (X n.natAbs + ripple n.natAbs z)) := by
  rcases le_total 0 n with h|h
  · conv_lhs => rw [← Int.natAbs_of_nonneg h]
    simp only [Int.cast_natCast]
    exact twin_ripple _ _
  have e : n = -(n.natAbs : ℤ) := by omega
  conv_lhs => rw [e]
  let m := n.natAbs
  change Twin (fun l => X ((-(m:ℤ) : ℤ)) / (((-(m:ℤ) : ℤ):ℂ)*z + l)) _
  have f (l : ℤ) : X ((-(m:ℤ) : ℤ)) / (((-(m:ℤ) : ℤ):ℂ)*z + l) =
      X m / ((m:ℂ)*z + ((-l:ℤ):ℂ)) := by
    rw [Int.cast_neg,Int.cast_natCast,X_neg,Int.cast_neg, Int.cast_natCast, neg_mul,
      ← neg_div_neg_eq]
    simp [add_comm]
  simp_rw [f]
  exact (twin_ripple m z).negate

lemma sum_ripple_int (z : ℍ) :
    HasSum (fun n : ℤ => ripple n.natAbs z) (2 * (theta z - 1)) := by
  have h := (hasSum_pnat_iff_hasSum_succ (f := fun n => ripple n z)).mp (ripple_sum z)
  have hp : HasSum (fun i : ℕ => ripple ((i:ℤ)+1).natAbs z) (theta z - 1) :=
    h.congr_fun fun i => by rw [show ((i:ℤ)+1).natAbs = i+1 by omega]
  simpa [two_mul] using HasSum.of_add_one_of_neg_add_one (f := fun i => ripple i.natAbs z)
    (m' := theta z - 1) hp (by simpa only [Int.natAbs_neg] using hp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Rankin
