module

public import OAI.NumberTheory.BSD.AG.FMat.Defs

/-!
# Vectors with finite-support matrices

* `FMat.vecMul`, `FMat.mulVec` multiply Finsupp row and column vectors.
* `FMat.rowAt` embeds a vector at a single row.
* `FMat.outer` is the outer square of a **row** (`v† v`).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n p R S ι : Type*} {s : Finset m} {t : Finset n}

/-! ## Row/column conversion -/

section convert
variable [Zero R]

theorem row_injective : Function.Injective (row (n := n) (R := R)) :=
  fun _ _ h => Finsupp.ext fun j => congrArg (fun x : FMat Unit n R => x () j) h

theorem col_injective : Function.Injective (col (m := m) (R := R)) :=
  fun _ _ h => Finsupp.ext fun i => congrArg (fun x : FMat m Unit R => x i ()) h

@[simp] theorem row_inj {u v : n →₀ R} : row u = row v ↔ u = v := row_injective.eq_iff

@[simp] theorem col_inj {u v : m →₀ R} : col u = col v ↔ u = v := col_injective.eq_iff

@[simp] theorem rf_row (v : n →₀ R) (i) : (row v).rf i = v := by ext; rfl

@[simp] theorem cf_col (v : m →₀ R) (j) : (col v).cf j = v := by ext; rfl

end convert

section zero
variable [Zero R]

@[simp] theorem row_zero :
    row (0 : n →₀ R) = 0 := by ext; rfl

@[simp] theorem col_zero :
    col (0 : m →₀ R) = 0 := by ext; rfl

@[simp] theorem rf_zero (i : m) :
    rf (0 : FMat m n R) i = 0 := by ext; rfl

@[simp] theorem cf_zero (j : n) :
    cf (0 : FMat m n R) j = 0 := by ext; rfl

end zero

section add
variable [AddCommMonoid R]

@[simp] theorem row_add (x y : n →₀ R) :
    row (x + y) = row x + row y := by ext; rfl

@[simp] theorem col_add (x y : m →₀ R) :
    col (x + y) = col x + col y := by ext; rfl

@[simp] theorem rf_add (x y : FMat m n R) (i : m) :
    rf (x + y) i = rf x i + rf y i := by ext; rfl

@[simp] theorem cf_add (x y : FMat m n R) (j : n) :
    cf (x + y) j = cf x j + cf y j := by ext; rfl

@[simp] theorem row_sum (l : Finset ι) (f : ι → n →₀ R) :
    row (∑ k ∈ l, f k) = ∑ k ∈ l, row (f k) := by ext; simp [Finsupp.finsetSum_apply]

@[simp] theorem col_sum (l : Finset ι) (f : ι → m →₀ R) :
    col (∑ k ∈ l, f k) = ∑ k ∈ l, col (f k) := by ext; simp [Finsupp.finsetSum_apply]

@[simp] theorem rf_sum (l : Finset ι) (f : ι → FMat m n R) (i : m) :
    rf (∑ k ∈ l, f k) i = ∑ k ∈ l, rf (f k) i := by ext; simp [Finsupp.finsetSum_apply]

@[simp] theorem cf_sum (l : Finset ι) (f : ι → FMat m n R) (j : n) :
    cf (∑ k ∈ l, f k) j = ∑ k ∈ l, cf (f k) j := by ext; simp [Finsupp.finsetSum_apply]

end add

section smul
variable [Zero R] [SMulZeroClass S R]

@[simp] theorem row_smul (c : S) (x : n →₀ R) :
    row (c • x) = c • row x := by ext; rfl

@[simp] theorem col_smul (c : S) (x : m →₀ R) :
    col (c • x) = c • col x := by ext; rfl

@[simp] theorem rf_smul (c : S) (x : FMat m n R) (i : m) :
    rf (c • x) i = c • rf x i := by ext; rfl

@[simp] theorem cf_smul (c : S) (x : FMat m n R) (j : n) :
    cf (c • x) j = c • cf x j := by ext; rfl

end smul

section group
variable [AddCommGroup R]

@[simp] theorem row_neg (x : n →₀ R) :
    row (-x) = -row x := by ext; rfl

@[simp] theorem col_neg (x : m →₀ R) :
    col (-x) = -col x := by ext; rfl

@[simp] theorem rf_neg (x : FMat m n R) (i : m) :
    rf (-x) i = -rf x i := by ext; rfl

@[simp] theorem cf_neg (x : FMat m n R) (j : n) :
    cf (-x) j = -cf x j := by ext; rfl

@[simp] theorem row_sub (x y : n →₀ R) :
    row (x - y) = row x - row y := by ext; rfl

@[simp] theorem col_sub (x y : m →₀ R) :
    col (x - y) = col x - col y := by ext; rfl

@[simp] theorem rf_sub (x y : FMat m n R) (i : m) :
    rf (x - y) i = rf x i - rf y i := by ext; rfl

@[simp] theorem cf_sub (x y : FMat m n R) (j : n) :
    cf (x - y) j = cf x j - cf y j := by ext; rfl

end group

/-! ## Row and column multiplication -/

section mul
variable [Semiring R]

theorem vecMul_apply (v : m →₀ R) (A : FMat m n R) (j) :
    vecMul v A j = ∑ i ∈ v.support, v i * A i j :=
  (Cols.row (v := v) (Finset.Subset.refl _)).mul_apply (B := A) () j

theorem mulVec_apply (A : FMat m n R) (v : n →₀ R) (i) :
    A.mulVec v i = ∑ j ∈ v.support, A i j * v j :=
  (Rows.col (v := v) (Finset.Subset.refl _)).mul_apply (A := A) i ()

theorem Cols.support_vecMul {A : FMat m n R} (h : A.Cols t) (v : m →₀ R) :
    (vecMul v A).support ⊆ t :=
  (h.mul (A := FMat.row v)).support_rf ()

theorem Rows.support_mulVec {A : FMat m n R} (h : A.Rows s) (v : n →₀ R) :
    (A.mulVec v).support ⊆ s :=
  (h.mul (B := FMat.col v)).support_cf ()

theorem vecMul_vecMul (v : m →₀ R) (A : FMat m n R) (B : FMat n p R) :
    vecMul (vecMul v A) B = vecMul v (A * B) :=
  row_injective (FMat.mul_assoc (row v) A B)

theorem mulVec_mulVec (A : FMat m n R) (B : FMat n p R) (v : p →₀ R) :
    A.mulVec (B.mulVec v) = (A * B).mulVec v :=
  col_injective (FMat.mul_assoc A B (col v)).symm

theorem rf_mul (A : FMat m n R) (B : FMat n p R) (i) :
    (A * B).rf i = vecMul (A.rf i) B := by ext; rfl

theorem cf_mul (A : FMat m n R) (B : FMat n p R) (j) :
    (A * B).cf j = A.mulVec (B.cf j) := by ext; rfl

theorem single_vecMul_apply (i : m) (x : R) (A : FMat m n R) (j) :
    vecMul (Finsupp.single i x) A j = x * A i j := by
  have h : (row (Finsupp.single i x)).Cols {i} :=
    .row Finsupp.support_single_subset
  simpa [vecMul] using h.mul_apply (B := A) () j

@[simp] theorem single_vecMul (i : m) (x : R) (A : FMat m n R) :
    vecMul (Finsupp.single i x) A = x • A.rf i := by
  ext; simp [single_vecMul_apply]

theorem mulVec_single_apply (A : FMat m n R) (j : n) (x : R) (i) :
    A.mulVec (Finsupp.single j x) i = A i j * x := by
  have h : (col (Finsupp.single j x)).Rows {j} :=
    .col Finsupp.support_single_subset
  simpa [mulVec] using h.mul_apply (A := A) i ()

theorem vecMul_proj {v : m →₀ R} (h : v.support ⊆ s) :
    vecMul v (proj s) = v :=
  row_injective (Cols.row h).mul_proj

theorem proj_mulVec {v : m →₀ R} (h : v.support ⊆ s) :
    (proj s).mulVec v = v :=
  col_injective (Rows.col h).proj_mul

theorem vecMul_diag_apply [DecidableEq m] (v : m →₀ R) (s : Finset m)
    (f : m → R) (i) :
    vecMul v (diag s f) i = if i ∈ s then v i * f i else 0 :=
  mul_diag_apply (row v) s f () i

theorem vecMul_proj_apply [DecidableEq m] (v : m →₀ R) (s : Finset m) (i) :
    vecMul v (proj s) i = if i ∈ s then v i else 0 :=
  mul_proj_apply (row v) s () i

theorem deps_vecMul {v w : m →₀ R} {A : FMat m n R} (hA : A.Rows s)
    (h : ∀ i ∈ s, v i = w i) :
    vecMul v A = vecMul w A := by
  ext
  rw [hA.vecMul_apply, hA.vecMul_apply]
  exact Finset.sum_congr rfl fun i hi => by rw [h i hi]

end mul

@[simp] theorem mulVec_single [CommSemiring R] (A : FMat m n R) (j : n) (x : R) :
    A.mulVec (Finsupp.single j x) = x • A.cf j := by
  ext; simp [mulVec_single_apply, mul_comm]

/-! ## Bilinearity -/

section
variable [Semiring R]

@[simp] theorem zero_vecMul (a : FMat m n R) :
    vecMul (0 : m →₀ R) a = 0 := by
  apply row_injective
  simp only [row_vecMul, row_zero, FMat.zero_mul]

@[simp] theorem vecMul_zero (a : m →₀ R) :
    vecMul a (0 : FMat m n R) = 0 := by
  apply row_injective
  simp only [row_vecMul, row_zero, FMat.mul_zero]

@[simp] theorem zero_mulVec (a : n →₀ R) :
    mulVec (0 : FMat m n R) a = 0 := by
  apply col_injective
  simp only [col_mulVec, col_zero, FMat.zero_mul]

@[simp] theorem mulVec_zero (a : FMat m n R) :
    mulVec a (0 : n →₀ R) = 0 := by
  apply col_injective
  simp only [col_mulVec, col_zero, FMat.mul_zero]

theorem add_vecMul (x y : m →₀ R) (a : FMat m n R) :
    vecMul (x + y) a = vecMul x a + vecMul y a := by
  apply row_injective
  simp only [row_vecMul, row_add, FMat.add_mul]

theorem vecMul_add (a : m →₀ R) (x y : FMat m n R) :
    vecMul a (x + y) = vecMul a x + vecMul a y := by
  apply row_injective
  simp only [row_vecMul, row_add, FMat.mul_add]

theorem add_mulVec (x y : FMat m n R) (a : n →₀ R) :
    mulVec (x + y) a = mulVec x a + mulVec y a := by
  apply col_injective
  simp only [col_mulVec, col_add, FMat.add_mul]

theorem mulVec_add (a : FMat m n R) (x y : n →₀ R) :
    mulVec a (x + y) = mulVec a x + mulVec a y := by
  apply col_injective
  simp only [col_mulVec, col_add, FMat.mul_add]

theorem sum_vecMul (l : Finset ι) (f : ι → m →₀ R) (a : FMat m n R) :
    vecMul (∑ k ∈ l, f k) a = ∑ k ∈ l, vecMul (f k) a := by
  apply row_injective
  simp only [row_vecMul, row_sum, FMat.sum_mul]

theorem vecMul_sum (a : m →₀ R) (l : Finset ι) (f : ι → FMat m n R) :
    vecMul a (∑ k ∈ l, f k) = ∑ k ∈ l, vecMul a (f k) := by
  apply row_injective
  simp only [row_vecMul, row_sum, FMat.mul_sum]

theorem sum_mulVec (l : Finset ι) (f : ι → FMat m n R) (a : n →₀ R) :
    mulVec (∑ k ∈ l, f k) a = ∑ k ∈ l, mulVec (f k) a := by
  apply col_injective
  simp only [col_mulVec, col_sum, FMat.sum_mul]

theorem mulVec_sum (a : FMat m n R) (l : Finset ι) (f : ι → n →₀ R) :
    mulVec a (∑ k ∈ l, f k) = ∑ k ∈ l, mulVec a (f k) := by
  apply col_injective
  simp only [col_mulVec, col_sum, FMat.mul_sum]

end

section
variable [Ring R]

@[simp] theorem neg_vecMul (x : m →₀ R) (a : FMat m n R) :
    vecMul (-x) a = -vecMul x a := by
  apply row_injective
  simp only [row_vecMul, row_neg, FMat.neg_mul]

@[simp] theorem vecMul_neg (a : m →₀ R) (x : FMat m n R) :
    vecMul a (-x) = -vecMul a x := by
  apply row_injective
  simp only [row_vecMul, row_neg, FMat.mul_neg]

@[simp] theorem neg_mulVec (x : FMat m n R) (a : n →₀ R) :
    mulVec (-x) a = -mulVec x a := by
  apply col_injective
  simp only [col_mulVec, col_neg, FMat.neg_mul]

@[simp] theorem mulVec_neg (a : FMat m n R) (x : n →₀ R) :
    mulVec a (-x) = -mulVec a x := by
  apply col_injective
  simp only [col_mulVec, col_neg, FMat.mul_neg]

theorem sub_vecMul (x y : m →₀ R) (a : FMat m n R) :
    vecMul (x - y) a = vecMul x a - vecMul y a := by
  apply row_injective
  simp only [row_vecMul, row_sub, FMat.sub_mul]

theorem vecMul_sub (a : m →₀ R) (x y : FMat m n R) :
    vecMul a (x - y) = vecMul a x - vecMul a y := by
  apply row_injective
  simp only [row_vecMul, row_sub, FMat.mul_sub]

theorem sub_mulVec (x y : FMat m n R) (a : n →₀ R) :
    mulVec (x - y) a = mulVec x a - mulVec y a := by
  apply col_injective
  simp only [col_mulVec, col_sub, FMat.sub_mul]

theorem mulVec_sub (a : FMat m n R) (x y : n →₀ R) :
    mulVec a (x - y) = mulVec a x - mulVec a y := by
  apply col_injective
  simp only [col_mulVec, col_sub, FMat.mul_sub]

end

section
variable [Semiring R] [Semiring S] [Module S R]

@[simp] theorem smul_vecMul [IsScalarTower S R R] (c : S) (x : m →₀ R) (a : FMat m n R) :
    vecMul (c • x) a = c • vecMul x a := by
  apply row_injective
  simp only [row_vecMul, row_smul, FMat.smul_mul]

@[simp] theorem vecMul_smul [SMulCommClass S R R] (a : m →₀ R) (c : S) (x : FMat m n R) :
    vecMul a (c • x) = c • vecMul a x := by
  apply row_injective
  simp only [row_vecMul, row_smul, FMat.mul_smul]

@[simp] theorem smul_mulVec [IsScalarTower S R R] (c : S) (x : FMat m n R) (a : n →₀ R) :
    mulVec (c • x) a = c • mulVec x a := by
  apply col_injective
  simp only [col_mulVec, col_smul, FMat.smul_mul]

@[simp] theorem mulVec_smul [SMulCommClass S R R] (a : FMat m n R) (c : S) (x : n →₀ R) :
    mulVec a (c • x) = c • mulVec a x := by
  apply col_injective
  simp only [col_mulVec, col_smul, FMat.mul_smul]

end

/-! ## Embedding in one row -/

section rowAt

@[simp] theorem rf_rowAt [Zero R] (i : m) (v : n →₀ R) :
    (rowAt i v).rf i = v := by
  ext; simp [rowAt_apply]

theorem rf_rowAt_of_ne [Zero R] {i k : m} (h : k ≠ i) (v : n →₀ R) :
    (rowAt i v).rf k = 0 := by
  ext; simp [rowAt_apply, h]

theorem On.rowAt [Zero R] {i : m} {v : n →₀ R} (hi : i ∈ s) (hv : v.support ⊆ t) :
    (rowAt i v).On s t := ⟨.rowAt hi, .rowAt hv⟩

theorem In.rowAt [Zero R] {i : m} {v : m →₀ R} (hi : i ∈ s) (hv : v.support ⊆ s) :
    (rowAt i v).In s := On.rowAt hi hv

variable [Semiring R]

theorem rowAt_eq (i : m) (v : n →₀ R) :
    rowAt i v = single i () (1 : R) * row v := by
  ext; simp [single_mul_apply, rowAt_apply]

@[simp] theorem rowAt_zero (i : m) :
    rowAt i (0 : n →₀ R) = 0 := by simp [rowAt_eq]

@[simp] theorem rowAt_add (i : m) (v w : n →₀ R) :
    rowAt i (v + w) = rowAt i v + rowAt i w := by
  simp [rowAt_eq, FMat.mul_add]

@[simp] theorem rowAt_sum (i : m) (l : Finset ι) (f : ι → n →₀ R) :
    rowAt i (∑ k ∈ l, f k) = ∑ k ∈ l, rowAt i (f k) := by
  simp [rowAt_eq, FMat.mul_sum]

@[simp] theorem rowAt_single (i : m) (j : n) (x : R) :
    rowAt i (Finsupp.single j x) = single i j x := by
  ext a b
  simp [rowAt_apply, single_apply, Finsupp.single_apply, eq_comm (a := j), ite_and]

theorem rowAt_mul (i : m) (v : n →₀ R) (A : FMat n p R) :
    rowAt i v * A = rowAt i (vecMul v A) := by
  simp [rowAt_eq, FMat.mul_assoc]

theorem mul_rowAt_apply (A : FMat m n R) (j : n) (v : p →₀ R) (a b) :
    (A * rowAt j v) a b = A a j * v b := by
  rw [(Rows.rowAt (Finset.mem_singleton_self j)).mul_apply]
  simp [rowAt_apply]

@[simp] theorem vecMul_rowAt (w : m →₀ R) (i : m) (v : n →₀ R) :
    vecMul w (rowAt i v) = w i • v := by
  ext; exact mul_rowAt_apply (row w) i v () _

theorem rowAt_rf (i : m) (A : FMat m n R) :
    rowAt i (A.rf i) = single i i (1 : R) * A := by
  ext; simp [rowAt_apply, single_mul_apply]

theorem Rows.sum_rowAt {A : FMat m n R} (h : A.Rows s) :
    ∑ i ∈ s, FMat.rowAt i (A.rf i) = A := by
  simp_rw [rowAt_rf]
  rw [← FMat.sum_mul]
  exact h.proj_mul

end rowAt

@[simp] theorem rowAt_neg [Ring R] (i : m) (v : n →₀ R) :
    rowAt i (-v) = -rowAt i v := by simp [rowAt_eq]

@[simp] theorem rowAt_sub [Ring R] (i : m) (v w : n →₀ R) :
    rowAt i (v - w) = rowAt i v - rowAt i w := by simp [sub_eq_add_neg]

@[simp] theorem rowAt_smul [Zero R] [SMulZeroClass S R]
    (i : m) (c : S) (v : n →₀ R) :
    rowAt i (c • v) = c • rowAt i v := by
  ext; simp [rowAt_apply, smul_ite]

/-! ## Outer squares -/

section outer
variable [Semiring R] [StarRing R]

@[simp] theorem star_outer (v : m →₀ R) : star (outer v) = outer v := adj_outer v

@[simp] theorem outer_zero : outer (0 : m →₀ R) = 0 := by simp [outer]

@[simp] theorem outer_single (i : m) (x : R) :
    outer (Finsupp.single i x) = single i i (star x * x) := by
  ext a b
  by_cases ha : a = i
  · subst a
    simp [single_apply, Finsupp.single_apply, eq_comm (a := i), mul_ite]
  · simp [single_apply, Finsupp.single_apply, ha]

theorem Rows.adj_mul_self {A : FMat m n R} (h : A.Rows s) :
    A.adj * A = ∑ i ∈ s, outer (A.rf i) := by
  ext; simp [h.mul_apply]

theorem rowAt_adj_mul (i : m) (v : n →₀ R) :
    (rowAt i v).adj * rowAt i v = outer v := by
  rw [(Rows.rowAt (Finset.mem_singleton_self i)).adj_mul_self]
  simp

theorem outer_smul [Semiring S] [StarRing S] [Module S R] [StarModule S R]
    [IsScalarTower S R R] [SMulCommClass S R R] (c : S) (v : m →₀ R) :
    outer (c • v) = (star c * c) • outer v := by
  rw [outer, row_smul, adj_smul, FMat.smul_mul, FMat.mul_smul, ← mul_smul]
  rfl

theorem outer_smul_of_trivial [Semiring S] [StarRing S] [TrivialStar S] [Module S R]
    [StarModule S R] [IsScalarTower S R R] [SMulCommClass S R R] (c : S) (v : m →₀ R) :
    outer (c • v) = c^2 • outer v := by
  rw [outer_smul, star_trivial, pow_two]

end outer

@[simp] theorem outer_neg [Ring R] [StarRing R] (v : m →₀ R) :
    outer (-v) = outer v := by ext; simp

end OAI.NumberTheory.BSD.FMat
