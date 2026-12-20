module

public import OAI.NumberTheory.BSD.AG.FMat.Defs
public import OAI.NumberTheory.BSD.AG.FMat.DetUpdate

/-!
# Determinants and inverses of finite-support matrices

Identities on a scope, including affineness along rank-one updates, and determinants in blocks.
-/

public section
namespace OAI.NumberTheory.BSD.FMat

open scoped Classical

variable {m n R : Type*} [CommRing R] {s t : Finset m}

section basic
variable (A : FMat m m R)

@[simp] theorem det_empty : A.det ∅ = 1 := by simp [det_eq]
@[simp] theorem det_singleton (i : m) : A.det {i} = A i i := by
  rw [det_eq, Matrix.det_eq_elem_of_subsingleton _ ⟨i, by simp⟩]
  rfl

@[simp] theorem det_zero (hs : s.Nonempty) : (0 : FMat m m R).det s = 0 := by
  have : Nonempty (s : Type _) := hs.coe_sort
  simp [det_eq]

theorem det_diag (f : m → R) : (diag s f).det s = ∏ i ∈ s, f i := by
  rw [det_eq, slice_diag, Matrix.det_diagonal]
  exact Finset.prod_attach s f

@[simp] theorem det_proj : (proj (R := R) s).det s = 1 := by simp [det_eq]

@[simp] theorem det_restrict : (A.restrict s s).det s = A.det s := by simp [det_eq]

@[simp] theorem det_pad [DecidableEq m] (B : Matrix s s R) :
    (pad B).det s = B.det := by simp [det_eq]

theorem det_smul {S} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R]
    [IsScalarTower S R R] (r : S) :
    (r • A).det s = r ^ s.card • A.det s := by
  rw [det_eq, det_eq, slice_smul, Matrix.det_smul_of_tower, Fintype.card_coe]

@[simp] theorem det_transpose : A.transpose.det s = A.det s := by
  rw [det_eq, det_eq]
  exact Matrix.det_transpose _

@[simp] theorem det_adj [StarRing R] : A.adj.det s = star (A.det s) := by
  simp [det_eq, Matrix.det_conjTranspose]

@[simp] theorem det_star [StarRing R] : (star A).det s = star (A.det s) := A.det_adj

variable {A} {B : FMat m m R}

theorem det_congr (h : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) :
    A.det s = B.det s :=
  congrArg Matrix.det (show A.slice s s = B.slice s s by ext i j; exact h _ i.2 _ j.2)

theorem Cols.det_mul (h : A.Cols s) :
    (A * B).det s = A.det s * B.det s := by
  simp only [det_eq, h.slice_mul, Matrix.det_mul]

theorem Rows.det_mul (h : B.Rows s) :
    (A * B).det s = A.det s * B.det s := by
  simp only [det_eq, h.slice_mul, Matrix.det_mul]

theorem In.det_conj [StarRing R] (h : A.In s) :
    (B.adj * A * B).det s = Star.star (B.det s) * A.det s * B.det s := by
  rw [h.2.mul.det_mul, h.1.det_mul, det_adj]

theorem Rows.det_conj [StarRing R] (h : B.Rows s) :
    (B.adj * A * B).det s = star (B.det s) * A.det s * B.det s := by
  rw [h.det_mul, h.adj.det_mul, det_adj]

theorem det_equiv {u : Finset n} {D : FMat n n R}
    (e : s ≃ u) (h : ∀ i j : s, A i j = D (e i) (e j)) :
    A.det s = D.det u := by
  have hs : A.slice s s = (D.slice u u).submatrix e e := by ext; apply h
  rw [det_eq, det_eq, hs, Matrix.det_submatrix_equiv_self]

theorem det_bijOn {u : Finset n} {D : FMat n n R} {f : m → n}
    (hf : Set.BijOn f s u) (h : ∀ i ∈ s, ∀ j ∈ s, A i j = D (f i) (f j)) :
    A.det s = D.det u :=
  det_equiv (hf.equiv f) (fun i j => h _ i.2 _ j.2)

theorem det_graph [StarRing R] {u : Finset n} {f : m → n}
    (hf : Set.BijOn f s u) (D : FMat n n R) :
    (graph (R := R) s f * D * (graph (R := R) s f).adj).det s = D.det u := by
  apply det_bijOn hf
  intro i hi j hj
  simp [mul_adj_graph_apply, hj, graph_mul_apply, hi]

end basic

section inverse
variable (A : FMat m m R)

theorem det_inv :
    (A.inv s).det s = Ring.inverse (A.det s) := by
  rw [det_eq, det_eq, slice_inv, Matrix.det_nonsing_inv]

@[simp] theorem adj_inv [StarRing R] :
    (A.inv s).adj = A.adj.inv s := by
  apply In.inv.adj.ext_slice In.inv
  simp only [slice_adj, slice_inv, Matrix.conjTranspose_nonsing_inv]

@[simp] protected theorem star_inv [StarRing R] :
    star (A.inv s) = (star A).inv s :=
  A.adj_inv

@[simp] theorem inv_restrict :
    (A.restrict s s).inv s = A.inv s := by
  apply In.inv.ext_slice In.inv
  simp

@[simp] theorem inv_proj :
    (proj (R := R) s).inv s = proj s := by
  apply In.inv.ext_slice In.proj
  simp

variable {A} {B : FMat m m R}

theorem Rows.mul_inv (h : A.Rows s) (hdet : IsUnit (A.det s)) :
    A * A.inv s = proj s := by
  refine On.ext_slice ⟨h.mul, In.inv.2.mul⟩ In.proj ?_
  rw [In.inv.1.slice_mul, slice_inv, slice_proj]
  exact Matrix.mul_nonsing_inv _ hdet

theorem Cols.inv_mul (h : A.Cols s) (hdet : IsUnit (A.det s)) :
    A.inv s * A = proj s := by
  refine On.ext_slice ⟨In.inv.1.mul, h.mul⟩ In.proj ?_
  rw [In.inv.2.slice_mul, slice_inv, slice_proj]
  exact Matrix.nonsing_inv_mul _ hdet

theorem inv_eq_left (h : B.In s) (he : B * A = proj s) :
    A.inv s = B := by
  apply In.inv.ext_slice h
  rw [slice_inv]
  apply Matrix.inv_eq_left_inv
  rw [← h.2.slice_mul, he, slice_proj]

theorem inv_eq_right (h : B.In s) (he : A * B = proj s) :
    A.inv s = B := by
  apply In.inv.ext_slice h
  rw [slice_inv]
  apply Matrix.inv_eq_right_inv
  rw [← h.1.slice_mul, he, slice_proj]

theorem In.inv_inv (h : A.In s) (hdet : IsUnit (A.det s)) :
    (A.inv s).inv s = A :=
  inv_eq_left h (h.1.mul_inv hdet)

theorem Cols.inv_mul_rev (h : A.Cols s) :
    (A * B).inv s = B.inv s * A.inv s := by
  apply In.inv.ext_slice (In.inv.mul In.inv)
  rw [slice_inv, h.slice_mul, In.inv.2.slice_mul, slice_inv, slice_inv,
    Matrix.mul_inv_rev]

theorem Rows.inv_mul_rev (h : B.Rows s) :
    (A * B).inv s = B.inv s * A.inv s := by
  apply In.inv.ext_slice (In.inv.mul In.inv)
  rw [slice_inv, h.slice_mul, In.inv.2.slice_mul, slice_inv, slice_inv,
    Matrix.mul_inv_rev]

end inverse

section blocks
variable [DecidableEq m] (A : FMat m m R)

theorem slice_fromBlocks (h : Disjoint s t) :
    ((A.slice (s ∪ t) (s ∪ t)).submatrix
      (Equiv.Finset.union s t h) (Equiv.Finset.union s t h)) =
    Matrix.fromBlocks (A.slice s s) (A.slice s t) (A.slice t s) (A.slice t t) := by
  ext (i|i) (j|j) <;> rfl

theorem det_fromBlocks (h : Disjoint s t) :
    A.det (s ∪ t) =
      (Matrix.fromBlocks (A.slice s s) (A.slice s t) (A.slice t s) (A.slice t t)).det := by
  rw [det_eq, ← slice_fromBlocks A h, Matrix.det_submatrix_equiv_self]

variable {A} {B : FMat m m R} {i : m}

/-- Determinant of a block lower triangular matrix. -/
theorem det_union (h : Disjoint s t) (hz : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) :
    A.det (s ∪ t) = A.det s * A.det t := by
  have : A.slice s t = 0 := by ext i j; exact hz _ i.2 _ j.2
  rw [det_fromBlocks A h, this, Matrix.det_fromBlocks_zero₁₂, det_eq, det_eq]

/-- Determinant of a block upper triangular matrix. -/
theorem det_union' (h : Disjoint s t) (hz : ∀ i ∈ t, ∀ j ∈ s, A i j = 0) :
    A.det (s ∪ t) = A.det s * A.det t := by
  rw [Finset.union_comm, det_union h.symm hz, mul_comm]

theorem det_insert (hi : i ∉ s) (hz : ∀ j ∈ s, A i j = 0) :
    A.det (insert i s) = A i i * A.det s := by
  rw [← Finset.singleton_union, det_union (by simpa using hi) (by simpa using hz), det_singleton]

theorem det_insert' (hi : i ∉ s) (hz : ∀ j ∈ s, A j i = 0) :
    A.det (insert i s) = A i i * A.det s := by
  rw [← Finset.singleton_union, det_union' (by simpa using hi) (by simpa using hz), det_singleton]

theorem Cols.det_add_union (hA : A.Cols s) (hB : B.Rows t) (h : Disjoint s t) :
    (A + B).det (s ∪ t) = A.det s * B.det t := by
  rw [det_union h]
  · refine congrArg₂ _ (det_congr ?_) (det_congr ?_)
    · intro i hi j hj
      rw [add_apply, hB (Finset.disjoint_left.mp h hi), add_zero]
    · intro i hi j hj
      rw [add_apply, hA (Finset.disjoint_right.mp h hj), zero_add]
  · intro i hi j hj
    rw [add_apply, hA (Finset.disjoint_right.mp h hj), zero_add]
    exact hB (Finset.disjoint_left.mp h hi)

theorem Rows.det_add_union (hA : A.Rows s) (hB : B.Cols t) (h : Disjoint s t) :
    (A + B).det (s ∪ t) = A.det s * B.det t := by
  rw [add_comm, Finset.union_comm, hB.det_add_union hA h.symm, mul_comm]

theorem In.det_add_union (hA : A.In s) (hB : B.In t) (h : Disjoint s t) :
    (A + B).det (s ∪ t) = A.det s * B.det t :=
  hA.1.det_add_union hB.2 h

theorem Cols.det_add_rowAt (hA : A.Cols s) (hi : i ∉ s) (v : m →₀ R) :
    (A + FMat.rowAt i v).det (insert i s) = A.det s * v i := by
  rw [← Finset.union_singleton,
    hA.det_add_union (.rowAt (by simp)) (by simpa using hi), det_singleton, rowAt_apply,
    ite_eq_left rfl]

theorem Cols.det_add_single (hA : A.Cols s) (hi : i ∉ s) (a : R) :
    (A + FMat.single i i a).det (insert i s) = A.det s * a := by
  rw [← Finset.union_singleton,
    hA.det_add_union (.single (by simp)) (by simpa using hi), det_singleton]
  simp

end blocks

section updates
variable {i : m}

theorem det_proj_add_rowAt (hi : i ∈ s) (v : m →₀ R) :
    (proj s + rowAt i v).det s = 1 + v i := by
  let t := s.erase i
  have h : ∀ j ∈ t, j ≠ i ∧ j ∈ s := fun _ hj => Finset.mem_erase.mp hj
  have hj : ∀ j ∈ t, (proj (R := R) s + rowAt i v) j i = 0 := by
    intro j hj; simp [proj_apply, rowAt_apply, (h j hj).1]
  have hdet := det_insert' (Finset.notMem_erase _ _) hj
  rw [Finset.insert_erase hi] at hdet
  have ht : (proj s + rowAt i v).det t = (proj (R := R) t).det t := by
    apply det_congr
    intro j hj k _
    simp [proj_apply, rowAt_apply, (h j hj).1, (h j hj).2, hj]
  rw [hdet, ht, det_proj, mul_one]
  simp [proj_apply, hi, rowAt_apply]

theorem det_shear {v : m →₀ R} (h : v i = 0) :
    (proj s + rowAt i v).det s = 1 := by
  by_cases hi : i ∈ s
  · rw [det_proj_add_rowAt hi, h, add_zero]
  rw [← det_proj (s := s)]
  apply det_congr
  intro j hj k _
  simp [rowAt_apply, ne_of_mem_of_not_mem hj hi]

variable [StarRing R] (A : FMat m m R) (v : m →₀ R)

theorem slice_outer :
    (outer v).slice s t =
      Matrix.vecMulVec (fun i : s => star (v i)) (fun j : t => v j) := by
  ext
  exact outer_apply ..

variable {S : Type*}

theorem det_add_smul_outer [Monoid S] [DistribMulAction S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (c : S) :
    (A + c • outer v).det s =
      A.det s + c • ((A + outer v).det s - A.det s) := by
  simp only [det_eq, slice_add, slice_smul, slice_outer,
    Matrix.det_add_smul_vecMulVec, Matrix.det_add_vecMulVec, add_sub_cancel_left]

theorem det_outer_mid_smul [Ring S] [Module S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (c : S) :
    (A + c • outer v).det s + (A - c • outer v).det s = 2 * A.det s := by
  rw [sub_eq_add_neg, ← neg_smul, det_add_smul_outer, det_add_smul_outer, neg_smul,
    add_add_add_comm, add_neg_cancel, add_zero, two_mul]

theorem det_outer_mid :
    (A + outer v).det s + (A - outer v).det s = 2 * A.det s := by
  simpa only [one_smul] using A.det_outer_mid_smul (s := s) v (1 : R)

end updates
end OAI.NumberTheory.BSD.FMat
