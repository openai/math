module

import OAI.ArithmeticGeometry.Langlands.PadicAlg.Binomial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.AlgebraAPI

/-!
# Ghost-stage tests at precision powers of p

Coordinates z compatible with a list of ghosts at triangular
precisions are determined modulo p, provided integral solution exists.
In Ainf we have such solutions from the coordinates at a stage of the
tilt. Their norms relate to Witt digits by a scale factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open DigitRing MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace

namespace DigitImpl

open ArithmeticGeometry.Langlands Langlands

variable {p : ℕ} [Fact p.Prime]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℚ_[p] A]
variable [NormOneClass A] [NormPowClass A] [CompleteSpace A] [IsUltrametricDist A]
local notation "F" => unitBall (Tilt p A)
local notation "W" => Ainf p A
local notation "L" => Real.log p


def gw (i : ℤ) : W →+* A :=
  (unitBall A).subtype.comp (Ainf.thetaIterate p A i)

lemma gw_integral (i : ℤ) (x : W) : Grade (gw i x) 0 :=
  grade_zero_iff.mpr (Ainf.thetaIterate p A i x).2

lemma val_F_pow (x : F) (n i : ℕ) :
    ((AG.pfrobEquiv _ p ^ n) x).val.val i = x.val.val i ^ (p^n) := by
  rw [Witt.pfrobEquiv_pow_apply]
  exact Tilt.val_pow ..

lemma gw_teich (x : F) (i h : ℕ) :
    gw ((i : ℤ)-h) (WittVector.teichmuller p x) = x.val.val h ^ (p^i) := by
  change (Ainf.thetaIterate p A _ _).val = _
  rw [Ainf.thetaIterate_teichmuller]
  let y := (AG.pfrobEquiv _ p ^ ((i : ℤ)-h)) x
  change y.val.val 0 = _
  rw [← Tilt.val_pow_p_pow y.val h 0, zero_add, ← val_F_pow, ← val_F_pow]
  unfold y
  have hm (e f : F ≃+* F) : e (f x) = (e * f) x := rfl
  rw [hm, ← zpow_natCast, ← zpow_add, show (h : ℤ) + (i-h) = i by omega, zpow_natCast]

lemma pp (p : ℕ) [Fact p.Prime] : 0 < (p : ℝ) :=
  by exact_mod_cast (Fact.out : p.Prime).pos

lemma exp_neg_mul_log (p n : ℕ) [Fact p.Prime] :
    Real.exp (-((n : ℝ) * Real.log p)) = (p : ℝ)⁻¹ ^ n := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (pp p), inv_pow]

omit [CompleteSpace A] [IsUltrametricDist A] [NormPowClass A] [NormOneClass A] in
lemma grade_mul_p (x : A) (n : ℕ) (b : ℝ) :
    Grade (p^n*x) (n*L + b) ↔ Grade x b := by
  rw [← map_natCast (algebraMap ℚ_[p] A), ← map_pow, ← Algebra.smul_def]
  rw [Grade, norm_smul, norm_pow, Padic.norm_p, neg_add, Real.exp_add, exp_neg_mul_log,
    mul_le_mul_iff_right₀ (pow_pos (inv_pos.mpr (pp p)) n)]
  exact Iff.rfl

omit [CompleteSpace A] [NormPowClass A] in
lemma grade_pow_diff {x y : A} (n : ℕ) (hy : Grade y 0) (hd : Grade (x-y) (L)) :
    Grade (x^(p^n)-y^(p^n)) ((n+1 : ℕ)*L) := by
  rw [Grade, Real.exp_neg, Real.exp_log (pp p)] at hd
  rw [Grade, exp_neg_mul_log]
  simpa only [one_pow, mul_one] using PadicAlg.norm_pow_pow_sub_le p n
    (grade_zero_iff.mp hy) (by rw [mul_one]; exact hd)

lemma gw_approx (x : W) (i : ℤ) (n : ℕ) :
    Grade (gw i x - ∑ j ∈ Finset.range n, (p : A)^j *
      gw i (WittVector.teichmuller p (x.digit j))) (n*L) := by
  obtain ⟨y,hy⟩ := x.dvd_sub_sum n
  have he := congrArg (gw i) hy
  rw [map_sub, map_sum] at he
  simp only [map_mul, map_pow, map_natCast, mul_comm _ ((p : A)^_)] at he
  rw [he, ← add_zero (n*L), grade_mul_p]
  exact gw_integral ..

lemma gw_test (x : W) (k h : ℕ) :
    GhostTest p k (fun j => (x.coeff j).val.val h)
      (fun i => gw ((i : ℤ)-h) x) := by
  intro i _
  rw [← Nat.cast_add_one]
  convert gw_approx x ((i : ℤ)-h) (i+1) using 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  dsimp only
  rw [gw_teich, ← WittVector.digit_pow]
  congr 1
  change ((x.digit j).val ^ (p^j)).val h ^ _ = _
  rw [Tilt.val_pow, ← pow_mul, ← pow_add, Nat.add_sub_of_le hji]

lemma grade_val (x : F) (h : ℕ) (b : ℝ) :
    Grade (x.val.val h) b ↔ Grade x (((p : ℝ)^h)*b) := by
  rw [Grade, Grade]
  change _ ↔ ‖x.val‖ ≤ _
  rw [← Tilt.norm_val_pow_eq_norm x.val h, ← Nat.cast_pow, ← mul_neg, Real.exp_nat_mul,
    pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le
      (pow_ne_zero h (Fact.out : p.Prime).ne_zero)]

lemma grade_F (x : F) : Grade x 0 :=
  grade_zero_iff.mpr x.2

lemma grade_val_int (x : F) (h : ℕ) : Grade (x.val.val h) 0 := by
  rw [grade_val, mul_zero]
  exact grade_F x

lemma grade_coeff (x : W) (i h : ℕ) (b : ℝ) :
    Grade ((x.coeff i).val.val h) ((p : ℝ)^((i : ℤ)-h)*b) ↔ Grade (x.digit i) b := by
  rw [grade_val, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ (pp p).ne',
    show (h : ℤ)+(i-h) = i by omega, zpow_natCast, ← WittVector.digit_pow]
  change Grade ((x.digit i).val ^ _) _ ↔ _
  rw [← Nat.cast_pow, grade_pow_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  exact Iff.rfl

omit [CompleteSpace A] [NormPowClass A] in
lemma test_step {z y : ℕ → A} {g : A} (i : ℕ)
    (hy : ∀ j < i, Grade (y j) 0)
    (hd : ∀ j < i, Grade (z j - y j) (L))
    (good : Grade
      (g - ∑ j ∈ Finset.range (i+1), (p : A)^j * y j ^ (p^(i-j))) (((i : ℝ)+1)*L)) :
    Grade (g - ∑ j ∈ Finset.range (i+1), (p : A)^j * z j ^ (p^(i-j))) (((i : ℝ)+1)*L)
      ↔ Grade (z i - y i) (L) := by
  let f (u : ℕ → A) := ∑ j ∈ Finset.range i, (p : A)^j * u j ^ (p^(i-j))
  have close : Grade (f z - f y) (((i : ℝ)+1)*L) := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    refine grade_sum fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e : ((i : ℝ)+1) * L = j*L + (((i-j+1 : ℕ) : ℝ))*L := by
      rw [Nat.cast_add, Nat.cast_sub hj.le, Nat.cast_one]
      ring
    rw [← mul_sub, e, grade_mul_p]
    exact grade_pow_diff _ (hy j hj) (hd j hj)
  rw [Finset.sum_range_succ, tsub_self, pow_zero, pow_one] at good ⊢
  let err (u : ℕ → A) := g - (f u + p^i*u i)
  change Grade (err z) _ ↔ _
  have left : Grade (err z + p^i*(z i-y i)) (((i : ℝ)+1)*L) := by
    rw [show err z + p^i*(z i-y i) = err y - (f z - f y) by unfold err; ring]
    exact good.sub close
  rw [← grade_mul_p (p := p) (z i-y i) i, ← show ((i : ℝ)+1)*L = i*L + L by ring]
  exact ⟨fun h => by simpa using left.sub h, fun h => by simpa using left.sub h⟩

lemma gw_test_iff (x : W) (h k : ℕ) (z : ℕ → A) :
    GhostTest p k z (fun i => gw ((i : ℤ)-h) x) ↔
      ∀ i < k, Grade (z i - (x.coeff i).val.val h) (L) := by
  constructor
  · intro hz i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      exact (test_step i (fun _ _ => grade_val_int ..)
        (fun j hj => ih j hj (hj.trans hi)) (gw_test x k h i hi)).mp (hz i hi)
  · exact fun hz i hi => (test_step i (fun _ _ => grade_val_int ..)
      (fun j hj => hz j (hj.trans hi)) (gw_test x k h i hi)).mpr (hz i hi)

theorem scalar_test : ScalarGhostTest :=
  fun x h k z => gw_test_iff x h k z

def Bound (k : ℕ) (x : W) (b : ℝ) : Prop :=
  ∀ i < k, Grade (x.digit i) b

lemma bound_zero (k : ℕ) (x : W) : Bound k x 0 :=
  fun _ _ => grade_F _

lemma Bound.mono {k x b d} (h : Bound (p := p) (A := A) k x b) (hd : d ≤ b) :
    Bound k x d :=
  fun i hi => (h i hi).mono hd

lemma bound_test {x : W} {z : ℕ → A} {b : ℝ} {h k : ℕ}
    (hb : ∀ i : ℕ, i < k → (p : ℝ)^((i : ℤ)-h)*b ≤ L)
    (hz : GhostTest p k z (fun i => gw ((i : ℤ)-h) x)) :
    Bound k x b ↔ ∀ i < k, Grade (z i) ((p : ℝ)^((i : ℤ)-h)*b) := by
  rw [gw_test_iff] at hz
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [← grade_coeff x i h]
  have hd := (hz i hi).mono (hb i hi)
  exact ⟨fun g => by simpa using hd.add g, fun g => by simpa using g.sub hd⟩

lemma lp (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma zero_of_all_val (x : F)
    (h : ∀ n, Grade (x.val.val n) (L)) : x = 0 := by
  refine Subtype.ext (eq_zero_of_grade (x := x.val) fun b => ?_)
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/L) hp
  exact ((grade_val _ _ _).mp (h n)).mono ((div_lt_iff₀ (lp p)).mp hn).le

lemma gw_ext {x y : W} (h : ∀ i, gw i x = gw i y) : x = y := by
  apply sub_eq_zero.mp
  refine WittVector.ext (fun j => ?_)
  rw [WittVector.zero_coeff]
  refine zero_of_all_val _ fun n => ?_
  have hz : GhostTest p (j+1) (fun _ => 0) (fun i => gw ((i : ℤ)-n) (x-y)) := by
    have pne := (Fact.out : p.Prime).ne_zero
    intro i _
    simp [h, zero_pow (pow_ne_zero _ pne)]
  simpa using (gw_test_iff _ _ _ _).mp hz j (Nat.lt_succ_self _)

lemma gw_near (x : W) (i : ℤ) :
    Grade (gw i x - gw i (WittVector.teichmuller p (x.coeff 0))) (L) := by
  simpa [WittVector.digit_zero_eq] using gw_approx x i 1

lemma gw_grade_zero (x : F) (b : ℝ) :
    Grade (gw 0 (WittVector.teichmuller p x)) b ↔ Grade x b := by
  rw [show (0 : ℤ) = ↑(0 : ℕ) - ↑(0 : ℕ) by simp, gw_teich, pow_zero,
    pow_one, grade_val, pow_zero, one_mul]

lemma Bound.grade {k : ℕ} {x : W} {b : ℝ}
    (h : Bound k x b) (hb : b ≤ k*L) :
    Grade (gw 0 x) b := by
  have ha := (gw_approx x 0 k).mono hb
  rw [← sub_add_cancel (gw 0 x) _]
  refine ha.add (grade_sum fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact ((grade_mul_p _ i _).mpr ((gw_grade_zero _ _).mpr (h i hi))).mono
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (lp p).le))

lemma bound_gain {k : ℕ} {x : W} {b : ℝ}
    (hb : b ≤ k*L) (hg : Grade (gw 0 x) b) (h : Bound k x (b-L)) :
    Bound 1 x b := by
  cases k with
  | zero => exact (bound_zero 1 x).mono (by simpa using hb)
  | succ k =>
    let u (i : ℕ) := (p : A)^i * gw 0 (WittVector.teichmuller p (x.digit i))
    have hs : Grade (∑ i ∈ Finset.range (k+1), u i) b := by
      simpa using hg.sub ((gw_approx x 0 _).mono hb)
    have ht : Grade (∑ i ∈ Finset.range k, u (i+1)) b := by
      refine grade_sum fun i hi => ?_
      specialize h (i+1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      refine ((grade_mul_p _ _ _).mpr ((gw_grade_zero _ _).mpr h)).mono ?_
      rw [Nat.cast_add, Nat.cast_one, add_mul]
      have : 0 ≤ (i : ℝ)*L := mul_nonneg (by positivity) (lp p).le
      linarith
    rw [Finset.sum_range_succ'] at hs
    have h₀ : Grade (u 0) b := by simpa using hs.sub ht
    intro i hi
    rw [show i = 0 by omega, ← gw_grade_zero]
    simpa [u] using h₀

lemma bound_one_iff (x : W) {b : ℝ} (hb : b ≤ L) :
    Bound 1 x b ↔ Grade (gw 0 x) b := by
  have hb' : b ≤ (1 : ℕ)*L := by simpa
  exact ⟨fun h => h.grade hb', fun hg =>
    bound_gain hb' hg ((bound_zero 1 x).mono (sub_nonpos.mpr hb))⟩

end DigitImpl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
