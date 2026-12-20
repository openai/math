module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Defs

/-!
# Algebra of finitary quaternion matrices

Basic contraction, adjunction, real linearity and trace.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

instance : StarModule ℝ ℍ where
  star_smul r q := by rw [star_trivial r, Quaternion.star_smul]

section Support

variable {s : Finset ι} {t : Finset κ} {A B : QMat ι κ}

theorem Rows.eq_zero (h : A.Rows s) {i} (hi : i ∉ s) (j : κ) :
    A i j = 0 :=
  Classical.byContradiction fun p => hi (h p)

theorem Cols.eq_zero (h : A.Cols t) {j} (hj : j ∉ t) (i : ι) :
    A i j = 0 :=
  Classical.byContradiction fun p => hj (h p)

theorem Rows.mono (h : A.Rows s) {s'} (hs : s ⊆ s') : A.Rows s' :=
  fun _ _ p => hs (h p)

theorem Cols.mono (h : A.Cols t) {t'} (ht : t ⊆ t') : A.Cols t' :=
  fun _ _ p => ht (h p)

@[simp] theorem rows_univ [Fintype ι] (A : QMat ι κ) : A.Rows Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

@[simp] theorem cols_univ [Fintype κ] (A : QMat ι κ) : A.Cols Finset.univ :=
  fun _ _ _ => Finset.mem_univ _

theorem Rows.add (hA : A.Rows s) (hB : B.Rows s) : (A+B).Rows s := by
  intro i j p
  by_contra hi
  rw [add_apply, hA.eq_zero hi, hB.eq_zero hi, add_zero] at p
  exact p rfl

theorem Rows.smul (hA : A.Rows s) (r : ℝ) : (r • A).Rows s := by
  intro i j p
  by_contra hi
  rw [smul_apply, hA.eq_zero hi, smul_zero] at p
  exact p rfl

theorem Rows.adj (hA : A.Rows s) : A.adj.Cols s :=
  fun _ _ p => hA (star_ne_zero.mp p)

theorem Cols.adj (hA : A.Cols t) : A.adj.Rows t :=
  fun _ _ p => hA (star_ne_zero.mp p)

end Support

section Adjoint

@[simp] theorem adj_adj (A : QMat ι κ) : A.adj.adj = A :=
  ext fun _ _ => star_star _

@[simp] theorem adj_eq_iff {A B : QMat ι κ} : A.adj = B.adj ↔ A = B := by
  exact ⟨fun h => by simpa only [adj_adj] using congrArg adj h, congrArg adj⟩

@[simp] theorem adj_zero : (0 : QMat ι κ).adj = 0 :=
  ext fun _ _ => star_zero ℍ

@[simp] theorem adj_neg (A : QMat ι κ) : (-A).adj = -A.adj :=
  ext fun i j => star_neg (A j i)

@[simp] theorem adj_add (A B : QMat ι κ) : (A+B).adj = A.adj + B.adj :=
  ext fun i j => star_add (A j i) (B j i)

@[simp] theorem adj_sub (A B : QMat ι κ) : (A-B).adj = A.adj - B.adj := by
  simp only [sub_eq_add_neg, adj_add, adj_neg]


@[simp] theorem adj_smul (r : ℝ) (A : QMat ι κ) : (r • A).adj = r • A.adj :=
  ext fun i j => by
    rw [adj_apply, smul_apply, smul_apply, star_smul, star_trivial, adj_apply]

@[simp] theorem adj_one [Finite ι] : (1 : QMat ι ι).adj = 1 := by
  classical
  refine ext fun i j => ?_
  rw [adj_apply, one_apply, one_apply, eq_comm (a := j)]
  split
  · exact star_one _
  · exact star_zero _

end Adjoint

section Mul

theorem mul_apply_of_rows (A : QMat ι κ) {B : QMat κ γ}
    {t} (hB : B.Rows t) (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hB (right_ne_zero_of_mul p))

theorem mul_apply_of_cols {A : QMat ι κ} {t} (hA : A.Cols t) (B : QMat κ γ)
    (i j) :
    (A * B) i j = ∑ k ∈ t, A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (fun _ p => hA (left_ne_zero_of_mul p))

theorem mul_apply_fintype [Fintype κ] (A : QMat ι κ) (B : QMat κ γ) (i j) :
    (A * B) i j = ∑ k, A i k * B k j :=
  mul_apply_of_cols (cols_univ _) _ _ _

theorem Rows.mul {A : QMat ι κ} {s} (hA : A.Rows s) (B : QMat κ γ) :
    (A * B).Rows s := by
  intro i j p
  by_contra hi
  exact p (by simp [mul_apply, hA.eq_zero hi])

theorem Cols.mul {B : QMat κ γ} {t} (hB : B.Cols t) (A : QMat ι κ) :
    (A * B).Cols t := by
  intro i j p
  by_contra hj
  exact p (by simp [mul_apply, hB.eq_zero hj])

@[simp] theorem zero_mul (A : QMat κ γ) :
    (0 : QMat ι κ) * A = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem mul_zero (A : QMat ι κ) :
    A * (0 : QMat κ γ) = 0 :=
  ext fun _ _ => by simp [mul_apply]

@[simp] theorem one_mul [Finite ι] (A : QMat ι κ) :
    (1 : QMat ι ι) * A = A := by
  classical
  let := Fintype.ofFinite ι
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

@[simp] theorem mul_one [Finite κ] (A : QMat ι κ) :
    A * (1 : QMat κ κ) = A := by
  classical
  let := Fintype.ofFinite κ
  exact ext fun _ _ => by simp [mul_apply_fintype, one_apply]

theorem mul_assoc (A : QMat ι κ) (B : QMat κ γ) (C : QMat γ δ) :
    (A * B) * C = A * (B * C) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  obtain ⟨u, hC⟩ := C.exists_rows
  refine ext fun i j => ?_
  simp_rw [mul_apply_of_rows _ hC, mul_apply_of_cols hA,
    mul_apply_of_rows _ hC, Finset.sum_mul, Finset.mul_sum, _root_.mul_assoc]
  rw [Finset.sum_comm]

theorem mul_add (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B + C) = A * B + A * C := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_cols hA, _root_.mul_add, Finset.sum_add_distrib]

theorem add_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A + B) * C = A * C + B * C := by
  obtain ⟨t, hC⟩ := C.exists_rows
  exact ext fun _ _ => by
    simp only [add_apply, mul_apply_of_rows _ hC, _root_.add_mul, Finset.sum_add_distrib]

@[simp] theorem mul_smul (A : QMat ι κ) (r : ℝ) (B : QMat κ γ) :
    A * (r • B) = r • (A * B) := by
  obtain ⟨t, hA⟩ := A.exists_cols
  exact ext fun _ _ => by
    simp only [mul_apply_of_cols hA, smul_apply, Finset.smul_sum, mul_smul_comm]

@[simp] theorem smul_mul (r : ℝ) (A : QMat ι κ) (B : QMat κ γ) :
    (r • A) * B = r • (A * B) := by
  obtain ⟨t, hB⟩ := B.exists_rows
  exact ext fun _ _ => by
    simp only [mul_apply_of_rows _ hB, smul_apply, Finset.smul_sum, smul_mul_assoc]

@[simp] theorem neg_mul (A : QMat ι κ) (B : QMat κ γ) :
    (-A) * B = -(A * B) := by
  simpa only [neg_one_smul] using smul_mul (-1) A B

@[simp] theorem mul_neg (A : QMat ι κ) (B : QMat κ γ) :
    A * (-B) = -(A * B) := by
  simpa only [neg_one_smul] using mul_smul A (-1) B

theorem sub_mul (A B : QMat ι κ) (C : QMat κ γ) :
    (A-B) * C = A * C - B * C := by
  simp only [sub_eq_add_neg, add_mul, neg_mul]

theorem mul_sub (A : QMat ι κ) (B C : QMat κ γ) :
    A * (B-C) = A * B - A * C := by
  simp only [sub_eq_add_neg, mul_add, mul_neg]

@[simp] theorem adj_mul (A : QMat ι κ) (B : QMat κ γ) :
    (A * B).adj = B.adj * A.adj := by
  obtain ⟨t, hA⟩ := A.exists_cols
  refine ext fun i j => ?_
  rw [adj_apply, mul_apply_of_cols hA, mul_apply_of_rows _ hA.adj]
  simp only [adj_apply, star_sum, star_mul]

instance : NonUnitalRing (QMat ι ι) where
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  zero_mul := zero_mul
  mul_zero := mul_zero

instance : StarRing (QMat ι ι) where
  star_involutive := adj_adj
  star_add := adj_add
  star_mul := adj_mul

instance : StarModule ℝ (QMat ι ι) where
  star_smul r A := by rw [star_trivial r]; exact adj_smul r A

instance : IsScalarTower ℝ (QMat ι ι) (QMat ι ι) where
  smul_assoc := smul_mul

instance : SMulCommClass ℝ (QMat ι ι) (QMat ι ι) where
  smul_comm _ _ _ := (mul_smul _ _ _).symm

instance [Finite ι] : Ring (QMat ι ι) where
  one_mul := one_mul
  mul_one := mul_one

instance [Finite ι] : Algebra ℝ (QMat ι ι) :=
  Algebra.ofModule smul_mul (fun r A B => mul_smul A r B)

end Mul

section Trace

theorem tr_of_rows {A : QMat ι ι} {s} (hA : A.Rows s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_of_cols {A : QMat ι ι} {s} (hA : A.Cols s) :
    A.tr = ∑ i ∈ s, (A i i).re :=
  finsum_eq_sum_of_support_subset _ (by
    intro i p
    exact hA (i := i) (j := i) (fun h => p (congrArg (fun q : ℍ => q.re) h)))

theorem tr_fintype [Fintype ι] (A : QMat ι ι) :
    A.tr = ∑ i, (A i i).re :=
  tr_of_rows (rows_univ _)

@[simp] theorem tr_zero : (0 : QMat ι ι).tr = 0 := by
  simp [tr]

@[simp] theorem tr_add (A B : QMat ι ι) : (A+B).tr = A.tr + B.tr := by
  classical
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  have a : A.Rows (s ∪ t) := hA.mono Finset.subset_union_left
  have b : B.Rows (s ∪ t) := hB.mono Finset.subset_union_right
  rw [tr_of_rows a, tr_of_rows b, tr_of_rows (a.add b)]
  simp only [add_apply, Quaternion.re_add, Finset.sum_add_distrib]

@[simp] theorem tr_smul (r : ℝ) (A : QMat ι ι) : (r • A).tr = r * A.tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  rw [tr_of_rows (hA.smul r), tr_of_rows hA]
  simp only [smul_apply, Quaternion.re_smul, smul_eq_mul, Finset.mul_sum]

@[simp] theorem tr_neg (A : QMat ι ι) : (-A).tr = -A.tr := by
  simpa only [neg_one_smul, neg_one_mul] using tr_smul (-1) A

@[simp] theorem tr_sub (A B : QMat ι ι) : (A-B).tr = A.tr - B.tr := by
  simp only [sub_eq_add_neg, tr_add, tr_neg]

@[simp] theorem tr_adj (A : QMat ι ι) : A.adj.tr = A.tr := by
  simp [tr]

@[simp] theorem tr_scalar (q : ℍ) : (scalar q).tr = q.re := by
  simp [tr_fintype]

theorem re_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on <;> simp_all

theorem re_mul_comm (p q : ℍ) : (p * q).re = (q * p).re := by
  simp [mul_comm]

theorem tr_mul_comm (A : QMat ι κ) (B : QMat κ ι) : (A*B).tr = (B*A).tr := by
  obtain ⟨s, hA⟩ := A.exists_rows
  obtain ⟨t, hB⟩ := B.exists_rows
  rw [tr_of_rows (hA.mul _), tr_of_rows (hB.mul _)]
  simp_rw [mul_apply_of_rows _ hA, mul_apply_of_rows _ hB, re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => re_mul_comm _ _))

theorem self_add_adj_unit (A : QMat Unit Unit) : A + A.adj = (2 * A.tr) • 1 := by
  refine ext ?_
  rintro ⟨⟩ ⟨⟩
  simp only [add_apply, adj_apply, smul_apply, one_apply, ite_true, tr_fintype]
  ext <;> simp [two_mul]

end Trace

end OAI.NumberTheory.BSD.RADCOM.QMat
