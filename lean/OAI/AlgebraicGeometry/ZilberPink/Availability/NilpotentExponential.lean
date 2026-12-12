module

public import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Operations on nilpotent exponentials

Cf. prior works on related logarithm operations
(e.g. OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix). Adapted intertwiners from OAI.NumberTheory.Transcendence.PeriodRelations.FP.Ops.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Availability

open OAI.NumberTheory.Transcendence Groups Matrix
open scoped Kronecker

variable {K : Type} [Field K] [CharZero K] {i j : Type}
variable [Fintype i] [Fintype j] [DecidableEq i] [DecidableEq j]
variable {A : Matrix i i K} {B : Matrix j j K}

-- Modified from OAI.NumberTheory.Transcendence.PeriodRelations.FP.Ops nilExp_sq_iff
lemma nilExp_sq (ha : IsNilpotent A) (hb : IsNilpotent B) {f : Matrix j i K}
    (h : f * A = B * f) : f * (nilExp A).val = (nilExp B).val * f := by
  rw [nilExp_val ha, nilExp_val hb]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have ha : A^(a+b) = 0 := by rw [pow_add, ha, Matrix.zero_mul]
  have hb : B^(a+b) = 0 := by rw [pow_add, hb, Matrix.mul_zero]
  rw [IsNilpotent.exp_eq_sum ha, IsNilpotent.exp_eq_sum hb, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  clear hi
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_succ', ← Matrix.mul_assoc, h, Matrix.mul_assoc, ih, Matrix.mul_assoc]

omit [CharZero K] in
lemma nil_sum (ha : IsNilpotent A) (hb : IsNilpotent B) :
    IsNilpotent (fromBlocks A 0 0 B) := by
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,g⟩ := hb
  exact ⟨a+b, by rw [fromBlocks_diagonal_pow]; simp [pow_add, h, g]⟩

lemma nilExp_sum (ha : IsNilpotent A) (hb : IsNilpotent B) :
    nilExp (fromBlocks A 0 0 B) = glSum (nilExp A, nilExp B) := by
  apply Units.ext
  rw [glSum_val, nilExp_val ha, nilExp_val hb, nilExp_val (nil_sum ha hb)]
  obtain ⟨a,h⟩ := ha
  obtain ⟨b,g⟩ := hb
  have x : A^(a+b) = 0 := by simp [pow_add,h]
  have y : B^(a+b) = 0 := by simp [pow_add,g]
  have z : fromBlocks A 0 0 B ^ (a+b) = 0 := by simp [fromBlocks_diagonal_pow,x,y]
  rw [IsNilpotent.exp_eq_sum x, IsNilpotent.exp_eq_sum y, IsNilpotent.exp_eq_sum z]
  ext (_|_) (_|_) <;> simp [Matrix.sum_apply,fromBlocks_diagonal_pow]

omit [CharZero K] in
lemma nil_transpose (ha : IsNilpotent A) : IsNilpotent Aᵀ := by
  obtain ⟨a,h⟩ := ha
  exact ⟨a,by rw [← transpose_pow, h, transpose_zero]⟩

lemma nilExp_dual (ha : IsNilpotent A) :
    nilExp (-Aᵀ) = glDual (nilExp A) := by
  apply Units.ext
  rw [glDual_val, ← transpose_neg, ← nilExp_neg, nilExp_val_sum ha.neg,
    nilExp_val_sum (nil_transpose ha.neg)]
  simp only [transpose_sum, transpose_smul, transpose_pow]

-- Ring hom proof patterned after OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Matrix nilLog_kronecker
lemma nilExp_tensor (ha : IsNilpotent A) (hb : IsNilpotent B) :
    IsNilpotent (A ⊗ₖ 1 + 1 ⊗ₖ B) ∧
      nilExp (A ⊗ₖ 1 + 1 ⊗ₖ B) = glTens (nilExp A, nilExp B) := by
  let fl : Matrix i i K →+* Matrix (i × j) (i × j) K := {
    toFun a := a ⊗ₖ 1
    map_zero' := zero_kronecker _
    map_add' _ _ := add_kronecker ..
    map_one' := one_kronecker_one
    map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul] }
  let fr : Matrix j j K →+* Matrix (i × j) (i × j) K := {
    toFun a := 1 ⊗ₖ a
    map_zero' := kronecker_zero _
    map_add' _ _ := kronecker_add ..
    map_one' := one_kronecker_one
    map_mul' _ _ := by rw [← mul_kronecker_mul, one_mul] }
  change IsNilpotent (fl A + fr B) ∧ nilExp (fl A + fr B) = _
  have c : Commute (fl A) (fr B) := by
    change (A ⊗ₖ 1) * (1 ⊗ₖ B) = (1 ⊗ₖ B) * (A ⊗ₖ 1)
    simp [← mul_kronecker_mul]
  refine ⟨c.isNilpotent_add (ha.map _) (hb.map _),?_⟩
  apply Units.ext
  rw [nilExp_add (ha.map _) (hb.map _) c, Units.val_mul, glTens_val,
    nilExp_val (ha.map fl), nilExp_val (hb.map fr), nilExp_val ha, nilExp_val hb,
    ← ha.map_exp, ← hb.map_exp]
  simp [fl,fr,← mul_kronecker_mul]

lemma nilExp_int (ha : IsNilpotent A) (n : ℤ) :
    nilExp ((n:K) • A) = nilExp A ^ n := by
  obtain (⟨n,rfl⟩ | ⟨n,rfl⟩) : (∃ k : ℕ, n = k) ∨ ∃ k : ℕ, n = - (k : ℤ) := by
    rcases le_total 0 n with h|h
    · exact .inl ⟨n.toNat,by omega⟩
    · exact .inr ⟨(-n).toNat,by omega⟩
  · rw [Int.cast_natCast, nilExp_natCast_smul ha, zpow_natCast]
  · rw [Int.cast_neg,neg_smul,nilExp_neg,Int.cast_natCast,nilExp_natCast_smul ha,
      zpow_neg,zpow_natCast]

lemma nilExp_sub (ha : IsNilpotent A) (x : K) :
    ∃ B, (nilExp (x • A)).val - 1 = A * B := by
  rw [nilExp_val (ha.smul x)]
  obtain ⟨n,hn⟩ := ha.smul x
  have hz : (x • A) ^ (n+1) = 0 := by simp [pow_succ,hn]
  refine ⟨∑ i ∈ Finset.range n,
    ((i+1).factorial : ℚ)⁻¹ • x • (x • A)^i,?_⟩
  rw [IsNilpotent.exp_eq_sum hz, Finset.sum_range_succ', Matrix.mul_sum]
  simp [pow_succ']

end OAI.AlgebraicGeometry.ZilberPink.Availability
