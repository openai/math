module
public import Mathlib.LinearAlgebra.Matrix.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.Realize

/-!
Matrix reading of columns in `Raw`, given a basis.
`coord` means the matrix of rows; `embed` the columns matrix.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
open CategoryTheory Module

variable {K V R ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Ring R] [Algebra K R]
    {S X : Raw R} (B : Columns K V S X)
    (b : Basis ι K V) (s : S.shape)

/-- Row matrix. -/
def coord : Matrix ι X.shape R :=
  Matrix.of fun i a => (B.row (b.coord i)).matrix s a

/-- Column matrix. -/
def embed : Matrix X.shape ι R :=
  Matrix.of fun a i => (B.col (b i)).matrix a s

lemma coord_apply (i a) :
    B.coord b s i a = (B.row (b.coord i)).matrix s a := rfl

lemma embed_apply (a i) :
    B.embed b s a i = (B.col (b i)).matrix a s := rfl

lemma coord_proj : B.coord b s * X.proj = B.coord b s := by
  ext i a
  exact congrArg (· s a) (B.row (b.coord i)).right_matrix

lemma proj_embed : X.proj * B.embed b s = B.embed b s := by
  ext a i
  exact congrArg (· a s) (B.col (b i)).left_matrix

lemma coord_embed [DecidableEq ι] (one : S.proj s s = 1) :
    B.coord b s * B.embed b s = 1 := by
  ext i j
  change (B.col (b j) ≫ B.row (b.coord i)).matrix s s = _
  by_cases h : i = j <;> simp [Matrix.one_apply,one,h]

variable [Fintype ι]

lemma embed_coord [Subsingleton S.shape] :
    B.embed b s * B.coord b s = X.proj := by
  let : Unique S.shape := ⟨⟨s⟩,fun _ => Subsingleton.elim ..⟩
  rw [← Proj.Hom.matrix_id, ← B.total b]
  ext a a'
  simp only [Matrix.mul_apply, embed_apply, coord_apply, Raw.matrix_sum,
    Proj.Hom.matrix_comp, Matrix.sum_apply, Fintype.sum_unique]
  rfl

section

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Coordinate isomorphism with a standard free object. -/
def iso [Subsingleton S.shape] (c : Basis κ K V) (s : S.shape)
    (one : S.proj s s = 1) :
    X ≅ Raw.free R (.of κ) where
  hom := Raw.hom (B.coord c s) (B.coord_proj ..) (Matrix.one_mul _)
  inv := Raw.hom (B.embed c s) (Matrix.mul_one _) (B.proj_embed ..)
  hom_inv_id := Proj.Hom.ext_matrix (B.embed_coord ..)
  inv_hom_id := Proj.Hom.ext_matrix (B.coord_embed c s one)
end

variable {κ : Type*}

lemma coord_change (c : Basis κ K V) :
    (c.toMatrix b).map (algebraMap K R) * B.coord b s = B.coord c s := by
  ext j a
  rw [Matrix.mul_apply, coord_apply, ← B.sum_row b]
  simp [Matrix.sum_apply,coord_apply,Basis.toMatrix_apply, Algebra.smul_def]

lemma embed_change (c : Basis κ K V) :
    B.embed b s * (b.toMatrix c).map (algebraMap K R) = B.embed c s := by
  ext a j
  rw [Matrix.mul_apply, embed_apply, ← B.sum_col b]
  simp [Matrix.sum_apply,embed_apply,Basis.toMatrix_apply, Algebra.smul_def, Algebra.commutes]

section Arrow
variable {Y : Raw R} {W : Type*} [AddCommGroup W] [Module K W]
    (D : Columns K W S Y) (c : Basis κ K W)

omit [Fintype ι] in
lemma coord_matrix_embed_apply (f : X ⟶ Y) (j i) :
    (D.coord c s * f.matrix * B.embed b s) j i =
      (B.col (b i) ≫ f ≫ D.row (c.coord j)).matrix s s := rfl

lemma naturality [Fintype κ] [DecidableEq ι] (f : X ⟶ Y) (g : V →ₗ[K] W)
    (h : ∀ x, B.col x ≫ f = D.col (g x)) :
    D.coord c s * f.matrix =
      (g.toMatrix b c).map (algebraMap K R) * B.coord b s := by
  have h' u : f ≫ D.row u = B.row (g.dualMap u) :=
    B.col_ext fun x => by rw [← Category.assoc,h]; simp
  ext j a
  change (f ≫ D.row (c.coord j)).matrix s a = _
  rw [h', ← B.sum_row b, Matrix.mul_apply]
  simp [Matrix.sum_apply,Algebra.smul_def, LinearMap.toMatrix_apply,coord_apply]

lemma naturality_inv [Fintype κ] [DecidableEq ι] (f : X ⟶ Y) (g : V →ₗ[K] W)
    (h : ∀ x, B.col x ≫ f = D.col (g x)) :
    f.matrix * B.embed b s =
      D.embed c s * (g.toMatrix b c).map (algebraMap K R) := by
  ext a i
  change (B.col (b i) ≫ f).matrix a s = _
  rw [h, ← D.sum_col c, Matrix.mul_apply]
  simp [Matrix.sum_apply,Algebra.smul_def, LinearMap.toMatrix_apply,embed_apply, Algebra.commutes]

end Arrow
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Columns
