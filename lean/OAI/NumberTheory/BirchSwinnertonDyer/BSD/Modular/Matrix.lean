module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep

/-!
# Two by two matrix calculations
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

namespace Mat

variable {R : Type*} [CommRing R]

lemma trace_one : (1:Mat R).trace = 2 := by simp

lemma sq (A : Mat R) : A ^ 2 = A.trace • A - A.det • (1:Mat R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.trace_fin_two,Matrix.det_fin_two] <;> ring

lemma trace_sq (A : Mat R) : (A ^ 2).trace = A.trace ^ 2 - A.det * 2 := by
  rw [sq,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,
    trace_one,smul_eq_mul,smul_eq_mul,pow_two]

lemma det_sub_scalar (A : Mat R) (t : R) :
    (A - t • (1:Mat R)).det = A.det - t * A.trace + t ^ 2 := by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two]
  ring

lemma det_add (A B : Mat R) :
    (A + B).det = A.det + B.det + A.trace * B.trace - (A * B).trace := by
  simp [Matrix.det_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

lemma polar (A B : Mat R) :
    A * B + B * A = A.trace • B + B.trace • A -
      (A.trace * B.trace - (A * B).trace) • (1:Mat R) := by
  have h := sq (A+B)
  rw [pow_two,mul_add,add_mul,add_mul,← pow_two,← pow_two,sq,sq,det_add,
    Matrix.trace_add,smul_add,add_smul,add_smul,sub_smul,add_smul,add_smul] at h
  rw [sub_smul]
  linear_combination (norm := abel) h

variable {A : Mat R}

lemma det_neg (A : Mat R) : (-A).det = A.det := by simp [Matrix.det_neg]

lemma det_scalar (t : R) : (t • (1:Mat R)).det = t ^ 2 := by
  rw [Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one]

lemma IsScalar.comm (h : A.IsScalar) (B : Mat R) : Commute A B := by
  obtain ⟨t,rfl⟩ := h
  rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]

lemma IsScalar.trace_sq (h : A.IsScalar) (hd : A.det = 1) : A.trace ^ 2 = 4 := by
  obtain ⟨t,rfl⟩ := h
  rw [det_scalar] at hd
  rw [Matrix.trace_smul,trace_one,smul_eq_mul,mul_pow,hd]
  norm_num

lemma unip_sq (hd : A.det = 1) (ht : A.trace = 2) : (A - 1) ^ 2 = 0 := by
  rw [pow_two,mul_sub,sub_mul,← pow_two,sq,hd,ht,two_smul,one_smul,
    one_mul,mul_one]
  abel

lemma unip_pow (hd : A.det = 1) (ht : A.trace = 2) (n : ℕ) :
    A ^ n = 1 + (n:R) • (A - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (A - 1) * A = A - 1 := by
      have e := unip_sq hd ht
      rw [pow_two,mul_sub,mul_one,sub_eq_zero] at e
      exact e
    rw [pow_succ,ih,add_mul,smul_mul_assoc,h,one_mul,Nat.cast_succ,add_smul,one_smul]
    abel

lemma unip_eq [NoZeroDivisors R] (hd : A.det = 1) (ht : A.trace = 2) {n : ℕ}
    (hn : (n:R) ≠ 0) (he : A ^ n = 1) : A = 1 := by
  rw [unip_pow hd ht,add_eq_left] at he
  rw [← sub_eq_zero]
  ext i j
  exact (mul_eq_zero.mp (congrArg (fun M => M i j) he)).resolve_left hn

lemma trace_pm [NoZeroDivisors R] {t : R} (ht : t ^ 2 = 4) : t = 2 ∨ t = -2 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [ht]; norm_num)

lemma plusminus [NoZeroDivisors R] (h2 : (2:R) ≠ 0)
    (hd : A.det = 1) (ht : A.trace ^ 2 = 4) {n : ℕ}
    (hn : (n:R) ≠ 0) (he : A ^ n = 1) : A = 1 ∨ A = -1 := by
  rcases trace_pm ht with ht|ht
  · exact Or.inl (unip_eq hd ht hn he)
  · right
    rw [← neg_eq_iff_eq_neg]
    refine unip_eq (by rw [det_neg,hd]) (by rw [Matrix.trace_neg,ht,neg_neg])
      (n := 2*n) (by rw [Nat.cast_mul,Nat.cast_ofNat]; exact mul_ne_zero h2 hn) ?_
    rw [pow_mul,pow_two,neg_mul_neg,← pow_two,← pow_mul,mul_comm (2:ℕ),pow_mul,he,one_pow]

end Mat

lemma GRep.tr_conj' {R G : Type*} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] (ρ : GRep G R) (a g : G) :
    ρ.tr (a*g*a⁻¹) = ρ.tr g := by rw [GRep.tr_mul_comm,inv_mul_cancel_left]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
