module

public import OAI.NumberTheory.BSD.C02.Mat

/-! # Transposing row matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

universe u

variable {I : Type u} {K : Type} [Field K] {a : Atmos I K}
variable {A B C D : Row I}

namespace Mat

open scoped Classical

theorem transpose_entry (x : Mat a B A) (i : I) (j : A i) (k : B i) :
    x.transpose i j k = x i k j := rfl

@[simp] theorem transpose_transpose (x : Mat a B A) : x.transpose.transpose = x := rfl

@[simp] theorem transpose_zero : transpose (0 : Mat a B A) = 0 := rfl

@[simp] theorem transpose_one : transpose (1 : Mat a A A) = 1 :=
  ext fun _ => Matrix.transpose_one

@[simp] theorem transpose_add (x y : Mat a B A) :
    (x + y).transpose = x.transpose + y.transpose := rfl

@[simp] theorem transpose_neg (x : Mat a B A) :
    (-x).transpose = -x.transpose := rfl

@[simp] theorem transpose_sub (x y : Mat a B A) :
    (x - y).transpose = x.transpose - y.transpose := rfl

theorem transpose_mul (x : Mat a C B) (y : Mat a B A) :
    (x * y).transpose = y.transpose * x.transpose :=
  ext fun _ => Matrix.transpose_mul ..

theorem transpose_smul [CharZero K] [a.Air] (q : ℚ) (x : Mat a B A) :
    (q • x).transpose = q • x.transpose := rfl

theorem transpose_kron (x : Mat a B A) (y : Mat a D C) :
    (x.kron y).transpose = x.transpose.kron y.transpose := rfl

theorem transpose_pair (x : Mat a B A) (y : Mat a C A) :
    (x.pair y).transpose = x.transpose.copair y.transpose := by
  ext i j (k|k) <;> rfl

theorem transpose_copair (x : Mat a A B) (y : Mat a A C) :
    (x.copair y).transpose = x.transpose.pair y.transpose := by
  ext i (j|j) k <;> rfl

theorem transpose_block (x : Mat a B A) (y : Mat a D C) :
    (x.block y).transpose = x.transpose.block y.transpose := by
  ext i (j|j) (k|k) <;> rfl

variable (a A B)

@[simp] theorem transpose_inl : transpose (inl a A B) = fst a A B := by
  rw [inl, transpose_pair, transpose_one, transpose_zero, fst]

@[simp] theorem transpose_inr : transpose (inr a A B) = snd a A B := by
  rw [inr, transpose_pair, transpose_zero, transpose_one, snd]

@[simp] theorem transpose_fst : transpose (fst a A B) = inl a A B := by
  rw [← transpose_inl, transpose_transpose]

@[simp] theorem transpose_snd : transpose (snd a A B) = inr a A B := by
  rw [← transpose_inr, transpose_transpose]

variable {A B}

@[simp] theorem transpose_perm (e : Row.Iso A B) :
    (perm a e).transpose = perm a e.symm := by
  ext i j k
  simp only [transpose_entry, perm, Matrix.submatrix_apply, Matrix.one_apply]
  apply if_congr
  · exact (Equiv.symm_apply_eq ..).trans eq_comm
  all_goals rfl

variable {a} (A)

@[simp] theorem transpose_scalar {z : I → K} {c : ℝ} (hz : a.Weigh z c) :
    (scalar A hz).transpose = scalar A hz := by
  apply ext
  intro i
  simp [transpose_apply, scalar]

end Mat

namespace Change

/-- Transpose of an invertible row change. -/
def transpose (g : Change a A B) : Change a B A where
  hom := g.hom.transpose
  inv := g.inv.transpose
  hom_inv := by rw [← Mat.transpose_mul, inv_hom, Mat.transpose_one]
  inv_hom := by rw [← Mat.transpose_mul, hom_inv, Mat.transpose_one]

theorem transpose_hom (g : Change a A B) : g.transpose.hom = g.hom.transpose := rfl

theorem transpose_inv (g : Change a A B) : g.transpose.inv = g.inv.transpose := rfl

@[simp] theorem transpose_transpose (g : Change a A B) :
    g.transpose.transpose = g := rfl

@[simp] theorem transpose_refl (a : Atmos I K) (A) :
    (refl a A).transpose = refl a A :=
  ext Mat.transpose_one

theorem transpose_symm (g : Change a A B) :
    g.symm.transpose = g.transpose.symm := rfl

theorem transpose_trans (g : Change a A B) (h : Change a B C) :
    (g.trans h).transpose = h.transpose.trans g.transpose :=
  ext (Mat.transpose_mul ..)

@[simp] theorem transpose_perm (a : Atmos I K) (e : Row.Iso A B) :
    (perm a e).transpose = perm a e.symm :=
  ext (Mat.transpose_perm ..)

theorem transpose_sum (g : Change a A B) (h : Change a C D) :
    (g.sum h).transpose = g.transpose.sum h.transpose :=
  ext (Mat.transpose_block ..)

theorem transpose_prod (g : Change a A B) (h : Change a C D) :
    (g.prod h).transpose = g.transpose.prod h.transpose := rfl

@[simp] theorem transpose_scalar (A : Row I) {z : I → Kˣ} {c : ℝ} (hz : a.Rate z c) :
    (scalar A hz).transpose = scalar A hz :=
  ext (Mat.transpose_scalar A hz.1)

@[simp] theorem transpose_token (a : Atmos I K) [CharZero K] [a.Air] (A) (t : ℝ) :
    (token a A t).transpose = token a A t :=
  transpose_scalar A (a.rate_token t)

theorem Integral.transpose {g : Change a A B} (h : g.Integral) :
    g.transpose.Integral :=
  ⟨Mat.Integral.transpose h.1, Mat.Integral.transpose h.2⟩

end Change

end OAI.NumberTheory.BSD.C02
