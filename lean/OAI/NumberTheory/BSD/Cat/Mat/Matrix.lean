module

public import OAI.NumberTheory.BSD.Cat.Mat.Defs

/-!
# Matrix identities

On a stage object `X` with a *single-object* scalar action
`ρ : K →+* X.End`, a GL matrix `M` acts via `X.matrixIso ρ M`.
(In the case of a scalar system `S : C.Scalars K`, use `ρ := S.map X`.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {ι κ ι' : Type}
variable {X : C.Obj}
variable {A : ι → C.Obj} {B : κ → C.Obj} {D : ι' → C.Obj}

namespace Hom

lemma entry_ext [Finite ι] [Finite κ] {f g : C.pi A ⟶ₒ C.pi B}
    (h : ∀ i j, f.entry i j = g.entry i j) :
    f = g := by
  rw [← matrix_entry f, ← matrix_entry g]
  exact congrArg matrix (funext fun i => funext (h i))

lemma entry_comp [Finite ι] [Fintype κ] [Finite ι']
    (g : C.pi B ⟶ₒ C.pi D) (f : C.pi A ⟶ₒ C.pi B) (i j) :
    (g.comp f).entry i j = ∑ k, (g.entry i k).comp (f.entry k j) := by
  classical
  ext x
  rw [entry_apply, comp_apply, ← sum_entry_apply]
  simp [entry_apply]

section
variable [Finite ι] [Finite κ]

@[simp] lemma entry_zero (i j) :
    (0 : C.pi A ⟶ₒ C.pi B).entry i j = 0 := by
  rfl

@[simp] lemma entry_add (f g : C.pi A ⟶ₒ C.pi B) (i j) :
    (f + g).entry i j = f.entry i j + g.entry i j := rfl

@[simp] lemma entry_neg (f : C.pi A ⟶ₒ C.pi B) (i j) :
    (-f).entry i j = -f.entry i j := rfl

@[simp] lemma entry_sub (f g : C.pi A ⟶ₒ C.pi B) (i j) :
    (f - g).entry i j = f.entry i j - g.entry i j := rfl

def entryAdd (i j) : (C.pi A ⟶ₒ C.pi B) →+ (A j ⟶ₒ B i) :=
  ⟨⟨fun f => f.entry i j, rfl⟩, fun _ _ => rfl⟩

@[simp] lemma entryAdd_apply (i j) (f : C.pi A ⟶ₒ C.pi B) :
    entryAdd i j f = f.entry i j := rfl

lemma entry_sum {α : Type*} (s : Finset α) (f : α → C.pi A ⟶ₒ C.pi B) (i j) :
    (∑ a ∈ s, f a).entry i j = ∑ a ∈ s, (f a).entry i j :=
  map_sum (entryAdd i j) f s

end

end Hom

variable {K : Type*} [Semiring K] (ρ : K →+* X.End)

section
variable [Finite ι] [Finite κ]

@[simp] lemma entry_matrix (M : Matrix κ ι K) (i j) :
    (X.matrix ρ M).entry i j = ρ (M i j) := by
  unfold matrix
  rw [Hom.entry_matrix]

@[simp] lemma matrix_zero : X.matrix ρ (0 : Matrix κ ι K) = 0 :=
  Hom.entry_ext (by simp)

lemma matrix_add (M N : Matrix κ ι K) :
    X.matrix ρ (M + N) = X.matrix ρ M + X.matrix ρ N :=
  Hom.entry_ext (by simp)

def matrixAdd (X : C.Obj) (ρ : K →+* X.End) :
    Matrix κ ι K →+ (C.copies ι X ⟶ₒ C.copies κ X) :=
  ⟨⟨X.matrix ρ, matrix_zero ρ⟩, matrix_add ρ⟩

@[simp] lemma matrixAdd_apply (M : Matrix κ ι K) :
    X.matrixAdd ρ M = X.matrix ρ M := rfl

lemma matrix_sum {α : Type*} (s : Finset α) (M : α → Matrix κ ι K) :
    X.matrix ρ (∑ a ∈ s, M a) = ∑ a ∈ s, X.matrix ρ (M a) :=
  map_sum (X.matrixAdd ρ) M s

lemma matrix_map {R : Type*} [Semiring R] (φ : R →+* K) (M : Matrix κ ι R) :
    X.matrix ρ (M.map φ) = X.matrix (ρ.comp φ) M := rfl

end

lemma matrix_mul [Finite ι] [Fintype κ] [Finite ι']
    (M : Matrix ι' κ K) (N : Matrix κ ι K) :
    X.matrix ρ (M * N) = (X.matrix ρ M).comp (X.matrix ρ N) := by
  apply Hom.entry_ext
  intro i j
  rw [entry_matrix, Matrix.mul_apply, map_sum, Hom.entry_comp]
  simp_rw [map_mul, entry_matrix]; rfl

@[simp] lemma matrix_one [Finite ι] [DecidableEq ι] :
    X.matrix ρ (1 : Matrix ι ι K) = 1 := by
  cases nonempty_fintype ι
  ext x
  funext i
  rw [matrix_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

section
variable [Fintype ι] [DecidableEq ι]

def matrixRing (X : C.Obj) (ρ : K →+* X.End) :
    Matrix ι ι K →+* (C.copies ι X).End :=
  { X.matrixAdd ρ with
    map_one' := matrix_one ρ
    map_mul' := matrix_mul ρ }

@[simp] lemma matrixRing_apply (M : Matrix ι ι K) :
    X.matrixRing ρ M = X.matrix ρ M := rfl

/-- GL action on copies. -/
def matrixIso (X : C.Obj) (ρ : K →+* X.End) (M : (Matrix ι ι K)ˣ) :
    C.copies ι X ≅ₒ C.copies ι X :=
  ⟨X.matrix ρ M, by
    have hl : Function.LeftInverse (X.matrix ρ (M⁻¹).val) (X.matrix ρ M) := fun x => by
      rw [← Hom.comp_apply, ← matrix_mul]
      simp
    have hr : Function.RightInverse (X.matrix ρ (M⁻¹).val) (X.matrix ρ M) := fun x => by
      rw [← Hom.comp_apply, ← matrix_mul]
      simp
    exact ⟨hl.injective, hr.surjective⟩⟩

lemma matrixIso_hom (M : (Matrix ι ι K)ˣ) :
    (X.matrixIso ρ M).hom = X.matrix ρ M := rfl

lemma matrixIso_apply (M : (Matrix ι ι K)ˣ) (x : C.copies ι X) :
    X.matrixIso ρ M x = X.matrix ρ M x := rfl

lemma matrixIso_mul (M N : (Matrix ι ι K)ˣ) :
    X.matrixIso ρ (M * N) = (X.matrixIso ρ N).trans (X.matrixIso ρ M) := by
  ext x
  simp [matrixIso_apply, matrix_mul]

@[simp] lemma matrixIso_one :
    X.matrixIso ρ (1 : (Matrix ι ι K)ˣ) = .refl _ := by
  ext x
  simp [matrixIso_apply]

lemma matrixIso_inv (M : (Matrix ι ι K)ˣ) :
    X.matrixIso ρ M⁻¹ = (X.matrixIso ρ M).symm := by
  ext x
  apply (X.matrixIso ρ M).injective
  rw [Iso.apply_symm_apply, ← Iso.trans_apply, ← matrixIso_mul, mul_inv_cancel, matrixIso_one]
  rfl

end

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
