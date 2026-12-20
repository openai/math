module

public import OAI.NumberTheory.BSD.C07.Horiz.BookBasis

/-!
# Book matrix algebra

Here we isolate coordinate algebra from bounds and passage to the
arithmetic category. Sections are modeled by an arbitrary submodule
of `MarkVal`.
-/

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Horiz.Book

open Lit BigOperators
open scoped Kronecker

-- Local: no need here for restriction of scalars along intermediate
-- fields as a fallback (can make failed typeclass searches expensive).
attribute [-instance]
  IntermediateField.instSMulSubtypeMem
  IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem
  IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem
  IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

variable {B B' T : Book} {X Y : Space} {D : ℕ+} {S S' : Submodule Kalg MarkVal}

/-! ## Columns -/

theorem write_apply (B : Book) (D : ℕ+) (x : B.space.idx D → Kalg) :
    B.write D x = ∑ i, x i • B.vec D i :=
  rfl

theorem write_single (B : Book) (D : ℕ+) [DecidableEq (B.space.idx D)] (i) (a : Kalg) :
    B.write D (Pi.single i a) = a • B.vec D i := by
  simp [write_apply, Pi.single_apply]

theorem IsBasis.read_vec (h : B.IsBasis D S) [DecidableEq (B.space.idx D)] (i) :
    B.read D (B.vec D i) = Pi.single i 1 := by
  simpa [write_single] using h.read_write (Pi.single i 1)

theorem IsBasis.write_mem (h : B.IsBasis D S) (x : B.space.idx D → Kalg) :
    B.write D x ∈ S :=
  S.sum_mem fun _ _ => S.smul_mem _ (h.mem _)

def IsBasis.equiv (h : B.IsBasis D S) : (B.space.idx D → Kalg) ≃ₗ[Kalg] S where
  toLinearMap := (B.write D).codRestrict _ h.write_mem
  invFun v := B.read D v.val
  left_inv := h.read_write
  right_inv v := Subtype.ext (h.write_read v.prop)

theorem IsBasis.card (h : B.IsBasis D S) :
    Fintype.card (B.space.idx D) = Module.finrank Kalg S := by
  rw [← h.equiv.finrank_eq, Module.finrank_pi]

/-! ## Column matrices -/

theorem kmat_apply (B : Book) (v : ∀ D, X.idx D → MarkVal) (D : ℕ+) (i j) :
    B.kmat v D i j = B.read D (v D j) i :=
  rfl

theorem mat_apply (B : Book) (v : ∀ D, X.idx D → MarkVal) (D : ℕ+) :
    B.mat v D = (B.kmat v D).map ShaFiniteness.alg.val.toRingHom :=
  rfl

theorem mat_entry (B : Book) (v : ∀ D, X.idx D → MarkVal) (D : ℕ+) (i j) :
    B.mat v D i j = (B.read D (v D j) i : ℂ) :=
  rfl

theorem mat_congr (B : Book) {v v' : ∀ D, X.idx D → MarkVal}
    (h : ∀ j, v D j = v' D j) :
    B.mat v D = B.mat v' D := by
  ext; simp [mat_entry, h]

theorem mat_zero (B : Book) (X : Space) : B.mat 0 = (0 : X.Mat B.space) := by
  ext; simp [mat_entry]

theorem mat_add (B : Book) (v v' : ∀ D, X.idx D → MarkVal) :
    B.mat (v + v') = B.mat v + B.mat v' := by
  ext; simp [mat_entry]

theorem IsBasis.mat_vec (h : B.IsBasis D S) :
    B.mat B.vec D = (1 : B.space.Mat B.space) D := by
  classical
  ext; simp [mat_entry, h.read_vec, Matrix.one_apply, Pi.single_apply]
  split <;> simp

theorem kmat_mulVec (B : Book) (v : ∀ D, X.idx D → MarkVal) (x) :
    (B.kmat v D).mulVec x = B.read D (∑ i, x i • v D i) := by
  ext; simp [Matrix.mulVec, dotProduct, kmat_apply, Finset.sum_apply, mul_comm]

theorem mat_mul (B : Book) {v : ∀ D, X.idx D → MarkVal} {w : ∀ D, Y.idx D → MarkVal}
    (M : Matrix (X.idx D) (Y.idx D) Kalg)
    (hw : ∀ j, (∑ i, M i j • v D i) = w D j) :
    B.mat v D * M.map ShaFiniteness.alg.val.toRingHom = B.mat w D := by
  have h : B.kmat v D * M = B.kmat w D := by
    ext i j : 1
    change (B.kmat v D).mulVec (fun k => M k j) i = _
    rw [kmat_mulVec, hw]
    rfl
  rw [mat_apply, mat_apply, ← Matrix.map_mul, h]

theorem mat_reindex (B : Book) (v : ∀ D, X.idx D → MarkVal) (e : ∀ D, Y.idx D ≃ X.idx D) :
    B.mat v * Space.Mat.reindex e = B.mat (fun D i => v D (e D i)) := by
  classical
  ext; simp [Space.Mat.reindex, Matrix.mul_apply, mat_entry]

/-! ## Composition -/

theorem IsBasis.opMat_mul_mat (h : B.IsBasis D S) (T : Book)
    (f : ℕ+ → (MarkVal →ₗ[Kalg] MarkVal)) (v : ∀ D, X.idx D → MarkVal)
    (hv : ∀ j, v D j ∈ S) :
    B.opMat T (fun n => f n) D * B.mat v D = T.mat (fun n i => f n (v n i)) D := by
  rw [opMat, B.mat_apply]
  apply mat_mul
  intro j
  have e := congrArg (f D) (h.write_read (hv j))
  simpa [write_apply, kmat_apply] using e

theorem IsBasis.joinMat_mul_mat (h : B.IsBasis D S) (h' : B'.IsBasis D S') (T : Book)
    (v : ∀ D, X.idx D → MarkVal) (w : ∀ D, Y.idx D → MarkVal)
    (hv : ∀ j, v D j ∈ S) (hw : ∀ j, w D j ∈ S') :
    B.joinMat B' T D * ((B.mat v).tens (B'.mat w)) D =
      T.mat (X := X.tens Y) (fun n i => v n i.1 * w n i.2) D := by
  have kt : ((B.mat v).tens (B'.mat w)) D =
      (B.kmat v D ⊗ₖ B'.kmat w D).map ShaFiniteness.alg.val.toRingHom := by
    rw [Space.Mat.tens_apply, mat_apply, mat_apply]
    ext
    simp [Matrix.kroneckerMap_apply]
  rw [joinMat, kt]
  apply mat_mul
  rintro ⟨i, j⟩
  have e := congrArg₂ (·*·) (h.write_read (hv i)) (h'.write_read (hw j))
  rw [write_apply, write_apply, Finset.sum_mul_sum] at e
  change (∑ k : B.space.idx D × B'.space.idx D,
    (B.read D (v D i) k.1 * B'.read D (w D j) k.2) •
      (B.vec D k.1 * B'.vec D k.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul] at e
  exact e

/-! ## Multiplication -/

theorem mulMat_zero (B T : Book) : B.mulMat T 0 = 0 := by
  ext
  simp [mulMat, opMat, mat_entry]

theorem mulMat_add (B T : Book) (f g : ℕ+ → MarkVal) :
    B.mulMat T (f + g) = B.mulMat T f + B.mulMat T g := by
  ext
  simp [mulMat, opMat, mat_entry, add_mul]

theorem IsBasis.mulMat_one (h : B.IsBasis D S) :
    B.mulMat B 1 D = (1 : B.space.Mat B.space) D := by
  rw [mulMat, opMat, ← h.mat_vec]
  apply mat_congr
  intro j
  exact one_mul _

theorem IsBasis.mulMat_mul_mat (h : B.IsBasis D S) (T : Book)
    (f : ℕ+ → MarkVal) (v : ∀ D, X.idx D → MarkVal)
    (hv : ∀ j, v D j ∈ S) :
    B.mulMat T f D * B.mat v D = T.mat (fun n i => f n * v n i) D :=
  h.opMat_mul_mat T (fun n => LinearMap.mul Kalg MarkVal (f n)) v hv

theorem IsBasis.mulMat_mul (h : B'.IsBasis D S) (T : Book)
    (g f : ℕ+ → MarkVal) (hf : ∀ j, f D * B.vec D j ∈ S) :
    B.mulMat T (g * f) D = B'.mulMat T g D * B.mulMat B' f D := by
  rw [mulMat, opMat]
  refine Eq.trans ?_ (h.mulMat_mul_mat T g (fun n i => f n * B.vec n i) hf).symm
  apply mat_congr
  intro j
  exact mul_assoc _ _ _


end OAI.NumberTheory.BSD.Horiz.Book
