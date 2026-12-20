module
public import OAI.NumberTheory.BSD.C04.Herm.Defs

/-!
# Covariant reindexing of Hermitian matrices

`A.reindex e` with `e : ι ≃ κ`. Functoriality and compatibility with operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Herm

variable {ι κ μ ν R S : Type*}

section Equiv
variable [Star R]

theorem reindex_refl (A : Herm ι R) : A.reindex (.refl _) = A := rfl

theorem reindex_reindex (A : Herm ι R) (e : ι ≃ κ) (f : κ ≃ μ) :
    (A.reindex e).reindex f = A.reindex (e.trans f) := rfl

theorem reindex_symm_reindex (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).reindex e.symm = A := by
  rw [reindex_reindex, Equiv.self_trans_symm, reindex_refl]

theorem reindex_reindex_symm (A : Herm κ R) (e : ι ≃ κ) :
    (A.reindex e.symm).reindex e = A :=
  reindex_symm_reindex A e.symm

theorem reindex_apply_apply (A : Herm ι R) (e : ι ≃ κ) (i j : ι) :
    A.reindex e (e i) (e j) = A i j := by
  rw [reindex_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem res_reindex (A : Herm ι R) (e : ι ≃ κ) (f : μ → κ) :
    (A.reindex e).res f = A.res (e.symm ∘ f) := rfl

theorem reindex_res (A : Herm ι R) (f : κ → ι) (e : κ ≃ μ) :
    (A.res f).reindex e = A.res (f ∘ e.symm) := rfl

theorem map_reindex [Star S] (A : Herm ι R) (f : R → S)
    (hf : Function.Semiconj f star star) (e : ι ≃ κ) :
    (A.reindex e).map f hf = (A.map f hf).reindex e := rfl

/-- Reindexing equivalence. -/
def reindexEquiv (e : ι ≃ κ) : Herm ι R ≃ Herm κ R where
  toFun A := A.reindex e
  invFun A := A.reindex e.symm
  left_inv A := reindex_symm_reindex A e
  right_inv A := reindex_reindex_symm A e

@[simp] theorem reindexEquiv_apply (e : ι ≃ κ) (A : Herm ι R) :
    reindexEquiv e A = A.reindex e := rfl

theorem reindexEquiv_symm (e : ι ≃ κ) :
    (reindexEquiv (R := R) e).symm = reindexEquiv e.symm := rfl

theorem reindex_injective (e : ι ≃ κ) :
    Function.Injective (fun A : Herm ι R => A.reindex e) :=
  (reindexEquiv e).injective

theorem reindex_surjective (e : ι ≃ κ) :
    Function.Surjective (fun A : Herm ι R => A.reindex e) :=
  (reindexEquiv e).surjective

theorem reindex_inj {A B : Herm ι R} {e : ι ≃ κ} :
    A.reindex e = B.reindex e ↔ A = B :=
  (reindexEquiv e).injective.eq_iff

theorem reindex_eq_iff {A : Herm ι R} {B : Herm κ R} {e : ι ≃ κ} :
    A.reindex e = B ↔ A = B.reindex e.symm :=
  (reindexEquiv e).eq_symm_apply.symm

theorem reindex_smul [Star S] [TrivialStar S] [SMul S R] [StarModule S R]
    (s : S) (A : Herm ι R) (e : ι ≃ κ) :
    (s • A).reindex e = s • A.reindex e := rfl

end Equiv

section Add
variable [AddCommGroup R] [StarAddMonoid R]

theorem reindex_zero (e : ι ≃ κ) : (0 : Herm ι R).reindex e = 0 := rfl

theorem reindex_add (A B : Herm ι R) (e : ι ≃ κ) :
    (A+B).reindex e = A.reindex e + B.reindex e := rfl

theorem reindex_neg (A : Herm ι R) (e : ι ≃ κ) :
    (-A).reindex e = -(A.reindex e) := rfl

theorem reindex_sub (A B : Herm ι R) (e : ι ≃ κ) :
    (A-B).reindex e = A.reindex e - B.reindex e := rfl

/-- Reindexing additive equivalence. -/
def reindexAdd (e : ι ≃ κ) : Herm ι R ≃+ Herm κ R where
  __ := reindexEquiv e
  map_add' _ _ := rfl

@[simp] theorem reindexAdd_apply (e : ι ≃ κ) (A : Herm ι R) :
    reindexAdd e A = A.reindex e := rfl

theorem reindexAdd_symm (e : ι ≃ κ) :
    (reindexAdd (R := R) e).symm = reindexAdd e.symm := rfl

theorem reindex_sum {I : Type*} (s : Finset I) (A : I → Herm ι R) (e : ι ≃ κ) :
    (∑ i ∈ s, A i).reindex e = ∑ i ∈ s, (A i).reindex e :=
  _root_.map_sum (reindexAdd e) _ _

variable (S) [Semiring S] [Star S] [TrivialStar S] [Module S R] [StarModule S R]

/-- Reindexing linear equivalence. -/
def reindexLinear (e : ι ≃ κ) : Herm ι R ≃ₗ[S] Herm κ R where
  __ := reindexAdd e
  map_smul' _ _ := rfl

@[simp] theorem reindexLinear_apply (e : ι ≃ κ) (A : Herm ι R) :
    reindexLinear S e A = A.reindex e := rfl

theorem reindexLinear_symm (e : ι ≃ κ) :
    (reindexLinear (R := R) S e).symm = reindexLinear S e.symm := rfl

end Add

theorem cast_reindex (S : Type*) [CommRing R] [StarRing R] [Ring S] [StarRing S]
    [Algebra R S] [StarModule R S] (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).cast S = (A.cast S).reindex e := rfl

section Ring
variable [Ring R] [StarRing R]

theorem reindex_one (e : ι ≃ κ) : (1 : Herm ι R).reindex e = 1 := by
  classical
  ext i j
  rw [reindex_apply, one_apply, one_apply]
  simp

theorem reindex_diag [TrivialStar R] (d : ι → R) (e : ι ≃ κ) :
    (diag d).reindex e = diag (d ∘ e.symm) := by
  classical
  ext i j
  rw [reindex_apply, diag_apply, diag_apply]
  simp

theorem reindex_outer (v : ι → R) (e : ι ≃ κ) :
    (outer v).reindex e = outer (v ∘ e.symm) := rfl

theorem reindex_sumCongr_fromBlocks
    (A : Herm ι R) (B : Matrix ι κ R) (C : Herm κ R) (e : ι ≃ μ) (f : κ ≃ ν) :
    (fromBlocks A B C).reindex (Equiv.sumCongr e f) =
      fromBlocks (A.reindex e) (Matrix.reindex e f B) (C.reindex f) := by
  ext (i|i) (j|j) <;> rfl

theorem reindex_sumComm_fromBlocks
    (A : Herm ι R) (B : Matrix ι κ R) (C : Herm κ R) :
    (fromBlocks A B C).reindex (Equiv.sumComm ι κ) =
      fromBlocks C B.conjTranspose A := by
  ext (i|i) (j|j) <;> simp

variable [Finite ι]

theorem push_reindex_reindex [Finite μ] (A : Herm ι R) (M : Matrix κ ι R)
    (e : ι ≃ μ) (f : κ ≃ ν) :
    (A.reindex e).push (Matrix.reindex f e M) = (A.push M).reindex f := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite μ
  apply mat_injective
  rw [mat_push, mat_reindex, mat_reindex, mat_push, Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem reindex_push (A : Herm ι R) (M : Matrix κ ι R) (f : κ ≃ μ) :
    (A.push M).reindex f = A.push (Matrix.reindex f (.refl _) M) :=
  (push_reindex_reindex A M (.refl _) f).symm

variable [Finite κ]

theorem push_reindex (A : Herm ι R) (e : ι ≃ κ) (M : Matrix μ κ R) :
    (A.reindex e).push M = A.push (Matrix.reindex (.refl _) e.symm M) := by
  simpa only [reindex_symm_reindex, reindex_refl] using
    (push_reindex_reindex (A.reindex e) M e.symm (.refl _)).symm

theorem trace_reindex (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).trace = A.trace := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [trace_eq, trace_eq]
  exact e.symm.sum_comp (fun i => A i i)

theorem quad_reindex (A : Herm ι R) (e : ι ≃ κ) (v : κ → R) :
    (A.reindex e).quad v = A.quad (v ∘ e) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [quad_eq, quad_eq]
  symm
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  refine congrArg (star (v (e i)) * ·) ?_
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  exact congrArg (· * v (e j)) (reindex_apply_apply A e i j).symm

theorem quad_reindex_comp_symm (A : Herm ι R) (e : ι ≃ κ) (v : ι → R) :
    (A.reindex e).quad (v ∘ e.symm) = A.quad v := by
  rw [quad_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end Ring

section Order
variable [Ring R] [StarRing R] [PartialOrder R]

theorem reindex_nonneg_iff {A : Herm ι R} {e : ι ≃ κ} :
    0 ≤ A.reindex e ↔ 0 ≤ A := by
  rw [nonneg_iff, nonneg_iff]
  exact Matrix.posSemidef_submatrix_equiv _

theorem reindex_le_reindex_iff {A B : Herm ι R} {e : ι ≃ κ} :
    A.reindex e ≤ B.reindex e ↔ A ≤ B := by
  rw [le_iff, le_iff, ← reindex_sub]
  exact Matrix.posSemidef_submatrix_equiv _

/-- Reindexing order isomorphism. -/
def reindexOrder (e : ι ≃ κ) : Herm ι R ≃o Herm κ R where
  toEquiv := reindexEquiv e
  map_rel_iff' := reindex_le_reindex_iff

@[simp] theorem reindexOrder_apply (e : ι ≃ κ) (A : Herm ι R) :
    reindexOrder e A = A.reindex e := rfl

theorem reindexOrder_symm (e : ι ≃ κ) :
    (reindexOrder (R := R) e).symm = reindexOrder e.symm := rfl

theorem PD.reindex {A : Herm ι R} (ha : A.PD) (e : ι ≃ κ) :
    (A.reindex e).PD :=
  (pd_iff.mp ha).submatrix e.symm.injective

theorem pd_reindex_iff {A : Herm ι R} {e : ι ≃ κ} :
    (A.reindex e).PD ↔ A.PD := by
  refine ⟨fun h => ?_, fun h => h.reindex e⟩
  simpa only [reindex_symm_reindex] using h.reindex e.symm

end Order

variable [Finite ι] [Finite κ]

section CommRing
variable [CommRing R] [StarRing R]

theorem inv_reindex (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e)⁻¹ = A⁻¹.reindex e := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  apply mat_injective
  rw [mat_inv, mat_reindex, mat_reindex, mat_inv, Matrix.inv_reindex]

theorem det_reindex (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).det = A.det := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [det_eq, det_eq, mat_reindex, Matrix.det_reindex_self]

theorem delta_reindex [PartialOrder R] (A : Herm ι R) (e : ι ≃ κ) :
    (A.reindex e).delta = A.delta := by
  classical
  exact if_congr pd_reindex_iff (det_reindex A e) rfl

end CommRing

variable [Field R] [StarRing R]

theorem span_reindex (A : Herm ι R) (e : ι ≃ κ) (v : κ → R) :
    (A.reindex e).span v = A.span (v ∘ e) := by
  rw [span, span, inv_reindex, quad_reindex]

theorem span_reindex_comp_symm (A : Herm ι R) (e : ι ≃ κ) (v : ι → R) :
    (A.reindex e).span (v ∘ e.symm) = A.span v := by
  rw [span, span, inv_reindex, quad_reindex_comp_symm]

end OAI.NumberTheory.BSD.Herm
