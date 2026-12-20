module

public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import OAI.NumberTheory.BSD.C05.QEmb.Scale

/-!
# Width transport along rational axis embeddings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD

open Matrix

variable {ι κ σ : Type*} {R : Type*} [Field R] [StarRing R] [CharZero R]

namespace Herm

def lift [Finite ι] (A : Herm ι R) (e : QEmb ι κ) : Herm κ R :=
  A.push (e.M R)

lemma lift_eq_push [Finite ι] (A : Herm ι R) (e : QEmb ι κ) :
    A.lift e = A.push (e.M R) := rfl

lemma mat_lift [Fintype ι] (A : Herm ι R) (e : QEmb ι κ) :
    (A.lift e).mat = e.M R * A.mat * (e.M R)ᵀ := by
  have h : (e.M R)ᴴ = (e.M R)ᵀ := by ext; simp [QEmb.M_apply]
  rw [lift, mat_push, h]

lemma lift_lift [Finite ι] [Finite κ] (A : Herm ι R) (d : QEmb ι κ) (e : QEmb κ σ) :
    (A.lift d).lift e = A.lift (e.comp d) := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  apply mat_injective
  simp only [mat_lift, QEmb.M_comp, Matrix.transpose_mul, Matrix.mul_assoc]

variable [Finite ι]

@[simp] lemma lift_id (A : Herm ι R) : A.lift (QEmb.id ι) = A := by
  classical
  cases nonempty_fintype ι
  exact mat_injective (by simp [mat_lift, QEmb.M_id])

@[simp] lemma lift_zero (e : QEmb ι κ) : (0 : Herm ι R).lift e = 0 := by
  cases nonempty_fintype ι
  exact mat_injective (by simp [mat_lift])

lemma lift_add (A B : Herm ι R) (e : QEmb ι κ) :
    (A+B).lift e = A.lift e + B.lift e := by
  cases nonempty_fintype ι
  exact mat_injective (by simp [mat_lift, Matrix.mul_add, Matrix.add_mul])

lemma lift_smul [TrivialStar R] (a : R) (A : Herm ι R) (e : QEmb ι κ) :
    (a • A).lift e = a • A.lift e := by
  cases nonempty_fintype ι
  exact mat_injective (by simp [mat_lift])

def liftAdd (e : QEmb ι κ) : Herm ι R →+ Herm κ R where
  toFun A := A.lift e
  map_zero' := lift_zero _
  map_add' _ _ := lift_add ..

@[simp] lemma liftAdd_apply (e : QEmb ι κ) (A : Herm ι R) :
    liftAdd e A = A.lift e := rfl

def liftLin [TrivialStar R] (e : QEmb ι κ) : Herm ι R →ₗ[R] Herm κ R where
  toFun A := A.lift e
  map_add' _ _ := lift_add ..
  map_smul' _ _ := lift_smul ..

@[simp] lemma liftLin_apply [TrivialStar R] (e : QEmb ι κ) (A : Herm ι R) :
    liftLin e A = A.lift e := rfl

lemma lift_sub (A B : Herm ι R) (e : QEmb ι κ) :
    (A-B).lift e = A.lift e - B.lift e :=
  map_sub (liftAdd e) A B

lemma lift_pad (A : Herm ι R) (f : ι ↪ κ) :
    A.lift (QEmb.pad f) = A.pad f := by
  classical
  cases nonempty_fintype ι
  ext i j
  rw [mat_lift, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_in]
      simp [Matrix.mul_apply, QEmb.M_pad_apply]
    rw [pad_out_right _ _ _ hj]
    have h (x : ι) : j ≠ f x := fun he => hj ⟨x,he.symm⟩
    simp [QEmb.M_pad_apply, h]
  rw [pad_out_left _ _ hi]
  have h (x : ι) : i ≠ f x := fun he => hi ⟨x,he.symm⟩
  simp [Matrix.mul_apply, QEmb.M_pad_apply, h]

lemma lift_reindex (A : Herm ι R) (f : ι ≃ κ) :
    A.lift (QIso.reindex f) = A.reindex f := by
  rw [QIso.reindex_toQEmb, lift_pad]
  ext i j
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  simpa [reindex_apply] using A.pad_in f.toEmbedding i j

variable [Finite κ]

@[simp] lemma lift_symm (A : Herm ι R) (e : QIso ι κ) :
    (A.lift e.toQEmb).lift e.symm.toQEmb = A := by
  rw [lift_lift, ← QIso.comp_toQEmb, QIso.symm_comp, QIso.id_toQEmb, lift_id]

lemma lift_le_lift [PartialOrder R] {A B : Herm ι R} (h : A ≤ B) (e : QEmb ι κ) :
    A.lift e ≤ B.lift e := by
  cases nonempty_fintype ι
  rw [le_iff, ← lift_sub, lift, mat_push]
  exact (le_iff.mp h).mul_mul_conjTranspose_same _

lemma PD.lift [PartialOrder R] {A : Herm ι R} (h : A.PD) (e : QIso ι κ) :
    (A.lift e.toQEmb).PD := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [pd_iff, Herm.lift, mat_push]
  apply (pd_iff.mp h).mul_mul_conjTranspose_same
  classical
  apply Function.LeftInverse.injective (g := fun v => v ᵥ* e.symm.M R)
  intro v
  dsimp
  rw [Matrix.vecMul_vecMul, ← QEmb.M_comp, ← QIso.comp_toQEmb,
    QIso.comp_symm, QIso.id_toQEmb, QEmb.M_id, vecMul_one]

lemma lift_pd [PartialOrder R] (A : Herm ι R) (e : QIso ι κ) :
    (A.lift e.toQEmb).PD ↔ A.PD :=
  ⟨fun h => by simpa using h.lift e.symm, fun h => h.lift e⟩

lemma det_lift (A : Herm ι R) (e : QIso ι κ) :
    (A.lift e.toQEmb).det = e.scale * A.det := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  rw [det_eq, mat_lift, e.det_push, det_eq]

lemma delta_lift [PartialOrder R] (A : Herm ι R) (e : QIso ι κ) :
    (A.lift e.toQEmb).delta = e.scale * A.delta := by
  classical
  by_cases h : A.PD <;> simp [delta, lift_pd, h, det_lift]

lemma block_eq_lifts (A : Herm ι R) (B : Herm κ R) :
    A.block B = A.lift (QEmb.pad .inl) + B.lift (QEmb.pad .inr) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  ext (i|i) (j|j) <;>
    simp [mat_lift, Matrix.mul_apply, QEmb.M_pad_apply]

end Herm

namespace QIso

variable [Finite ι] [Finite κ]

def join (s : QIso (ι ⊕ κ) σ) (A : Herm ι R) (B : Herm κ R) : Herm σ R :=
  A.lift s.left + B.lift s.right

lemma join_eq (s : QIso (ι ⊕ κ) σ) (A : Herm ι R) (B : Herm κ R) :
    s.join A B = (A.block B).lift s.toQEmb := by
  rw [Herm.block_eq_lifts, Herm.lift_add, Herm.lift_lift, Herm.lift_lift]
  rfl

end QIso

lemma Herm.lift_outer [Fintype ι] (v : ι → R) (e : QEmb ι κ) :
    (Herm.outer v).lift e = Herm.outer (e.M R *ᵥ v) := by
  apply mat_injective
  rw [lift, mat_push, mat_outer, mat_outer, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, star_mulVec]

end OAI.NumberTheory.BSD
