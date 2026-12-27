module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Functor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.NatHom.LieHomOver

/-!
# The period matrix in bases over ℚ

Fix a basis b of Lie(Y) over ℚ. The matrix `M.perMatrix b` presents the
surjective period map `M.per` in our coordinates and the complexification
of b. It intertwines all 1-motive morphisms, including after base change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory _root_.Matrix Matrix Module

namespace BSD.Common

variable {Y Z : GS ℚ} [Y.IsSemiAV] [Z.IsSemiAV]
variable {a a' : Shape} (M : OneMotive Y a) (N : OneMotive Z a')
variable {I J : Type*} (b : Basis I ℚ Y.Lie) (c : Basis J ℚ Z.Lie)

namespace OneMotive

/-- Period matrix in a basis of Lie over ℚ. -/
def perMatrix : Matrix I M.shape ℂ :=
  of fun i j => (Y.lieBasisOver ℂ b).repr (M.perCol j) i

lemma perMatrix_apply (i : I) (j : M.shape) :
    M.perMatrix b i j = (Y.lieBasisOver ℂ b).repr (M.perCol j) i := rfl

lemma perMatrix_col [Finite I] (j : M.shape) :
    (M.perMatrix b).col j = (Y.lieBasisOver ℂ b).equivFun (M.perCol j) := rfl

lemma perMatrix_mulVec [Finite I] (v : M.shape → ℂ) :
    M.perMatrix b *ᵥ v = (Y.lieBasisOver ℂ b).equivFun (M.per v) := by
  rw [mulVec_sum_col, per_apply, map_sum]
  simp only [map_smul, perMatrix_col]

lemma perMatrix_mulVec_int [Finite I] (v : M.shape → ℤ) :
    M.perMatrix b *ᵥ (fun i => (v i : ℂ)) =
      (Y.lieBasisOver ℂ b).equivFun (M.perZ v) := by
  rw [perMatrix_mulVec, perZ_eq]

lemma perMatrix_mul_apply [Finite I] (A : Matrix M.shape J ℂ) (i : I) (j : J) :
    (M.perMatrix b * A) i j = (Y.lieBasisOver ℂ b).repr (M.per (A.col j)) i :=
  congrFun (M.perMatrix_mulVec b (A.col j)) i

lemma perMatrix_mul_castInt_apply [Finite I] (A : Matrix M.shape J ℤ) (i : I) (j : J) :
    (M.perMatrix b * A.castInt ℂ) i j = (Y.lieBasisOver ℂ b).repr (M.perZ (A.col j)) i :=
  congrFun (M.perMatrix_mulVec_int b (A.col j)) i

lemma perMatrix_surjective [Finite I] : Function.Surjective (M.perMatrix b).mulVec := by
  intro v
  obtain ⟨x, rfl⟩ := (Y.lieBasisOver ℂ b).equivFun.surjective v
  obtain ⟨w, rfl⟩ := M.per_surjective x
  exact ⟨w, M.perMatrix_mulVec b w⟩

/-- The period matrix admits a right inverse. -/
lemma perMatrix_split [Finite I] [DecidableEq I] :
    ∃ S : Matrix M.shape I ℂ, M.perMatrix b * S = 1 := by
  choose v hv using fun j : I => M.perMatrix_surjective b ((1 : Matrix I I ℂ).col j)
  exact ⟨of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩

lemma perMatrix_ker [Finite I] (v : M.shape → ℂ) :
    M.perMatrix b *ᵥ v = 0 ↔ M.per v = 0 := by
  rw [perMatrix_mulVec, EmbeddingLike.map_eq_zero_iff]

lemma perMatrix_toMatrix [Finite I] :
    M.perMatrix b =
      LinearMap.toMatrix (Pi.basisFun ℂ M.shape) (Y.lieBasisOver ℂ b) M.per := by
  ext i j
  rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, per_single, one_smul, perMatrix_apply]

lemma perMatrix_conj [Finite I] :
    M.perMatrix b * (M.cof.conj.castInt ℂ) = (M.perMatrix b).map (starRingEnd ℂ) := by
  ext i j
  rw [perMatrix_mul_castInt_apply, perZ_conj_col,
    GS.lieBasisOver_repr_smul, Matrix.map_apply, perMatrix_apply]
  rfl

end OneMotive

namespace GS
variable (Y)

/-- Absolute period matrix in a basis over ℚ. -/
abbrev perMatrix : Matrix I Y.cofShape ℂ := Y.emptyMotive.perMatrix b

lemma perMatrix_apply (i : I) (j : Y.cofShape) :
    Y.perMatrix b i j = (Y.lieBasisOver ℂ b).repr (Y.perCol j) i := rfl

variable [Finite I]

lemma perMatrix_col (j : Y.cofShape) :
    (Y.perMatrix b).col j = (Y.lieBasisOver ℂ b).equivFun (Y.perCol j) := rfl

lemma perMatrix_mulVec (v : Y.cofShape → ℂ) :
    Y.perMatrix b *ᵥ v = (Y.lieBasisOver ℂ b).equivFun (Y.per v) :=
  Y.emptyMotive.perMatrix_mulVec b v

lemma perMatrix_mulVec_int (v : Y.cofShape → ℤ) :
    Y.perMatrix b *ᵥ (fun i => (v i : ℂ)) =
      (Y.lieBasisOver ℂ b).equivFun (Y.perZ v) :=
  Y.emptyMotive.perMatrix_mulVec_int b v

lemma perMatrix_ker (v : Y.cofShape → ℂ) :
    Y.perMatrix b *ᵥ v = 0 ↔ Y.per v = 0 :=
  Y.emptyMotive.perMatrix_ker b v

lemma perMatrix_surjective : Function.Surjective (Y.perMatrix b).mulVec :=
  Y.emptyMotive.perMatrix_surjective b

lemma perMatrix_split [DecidableEq I] :
    ∃ S : Matrix Y.cofShape I ℂ, Y.perMatrix b * S = 1 :=
  Y.emptyMotive.perMatrix_split b

lemma perMatrix_conj :
    Y.perMatrix b * Y.cof.conj.castInt ℂ = (Y.perMatrix b).map (starRingEnd ℂ) :=
  Y.emptyMotive.perMatrix_conj b

end GS

namespace OneMotive

lemma perMatrix_left (i : I) (j : Y.cofShape) :
    M.perMatrix b i (M.left j) = Y.perMatrix b i j := by
  rw [perMatrix_apply, perCol_left, GS.perMatrix_apply]

lemma perMatrix_right (i : I) (j : a) :
    M.perMatrix b i (M.right j) = (Y.lieBasisOver ℂ b).repr (M.log j) i := rfl

lemma perMatrix_right_dual (i : I) (j : a) :
    M.perMatrix b i (M.right j) = Y.lieDualOver ℂ (b.coord i) (M.log j) :=
  LinearMap.congr_fun (Y.lieBasisBC_coord _ b i) (M.log j)

lemma perMatrix_inclMat :
    M.perMatrix b * M.inclMat ℂ = Y.perMatrix b := by
  ext
  rw [mul_inclMat_apply, perMatrix_left]

lemma perMatrix_ι :
    M.perMatrix b * M.ι.matrix.castInt ℂ = Y.perMatrix b := by
  rw [ι_matrix, castInt_inclMat, perMatrix_inclMat]

end OneMotive

variable [Fintype I] [DecidableEq I] [Finite J]

namespace OneMotive

variable {M N} {d : Matrix a' a ℤ}

lemma IsMapOver.perMatrix_bettiMat {u : Y.HomOver Z ℂ} (h : M.IsMapOver N u d) :
    N.perMatrix c * (M.bettiMat N u d).castInt ℂ =
      LinearMap.toMatrix (Y.lieBasisOver ℂ b) (Z.lieBasisOver ℂ c) u.lie * M.perMatrix b := by
  apply ext_of_mulVec_single
  intro
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    perMatrix_mulVec, perMatrix_mulVec, h.per]
  symm
  exact LinearMap.toMatrix_mulVec_repr (Y.lieBasisOver ℂ b) (Z.lieBasisOver ℂ c) u.lie _

lemma IsMapOver.perMatrix_geoMat {u : Y.HomOver Z (AlgebraicClosure ℚ)}
    (h : M.IsMapOver N u d) :
    N.perMatrix c * (M.geoMat N u d).castInt ℂ =
      (LinearMap.toMatrix (Y.lieBasisOver _ b) (Z.lieBasisOver _ c) u.lie).map qbarComplex *
        M.perMatrix b := by
  rw [geoMat, (h.mapOver qbarComplex).perMatrix_bettiMat b c, u.mapOver_lie_matrix]

lemma IsMapOver.perMatrix_mapOver {K : Type} [CommRing K] [Algebra ℚ K]
    {u : Y.HomOver Z K} (h : M.IsMapOver N u d) (i : K →ₐ[ℚ] ℂ) :
    N.perMatrix c * (M.bettiMat N (u.mapOver i) d).castInt ℂ =
      (LinearMap.toMatrix (Y.lieBasisOver _ b) (Z.lieBasisOver _ c) u.lie).map i *
        M.perMatrix b := by
  rw [(h.mapOver i).perMatrix_bettiMat b c, u.mapOver_lie_matrix]

lemma perMatrix_map {u : Y ⟶ Z} (h : M.IsMap N u d) :
    N.perMatrix c * (M.map N u d h).matrix.castInt ℂ =
      (LinearMap.toMatrix b c u.lie).map (algebraMap ℚ ℂ) * M.perMatrix b := by
  rw [map_matrix, h.baseChange.perMatrix_bettiMat b c,
    u.baseChange_lie, u.toMatrix_lieOver]

variable (M)

lemma perMatrix_basis (b' : Basis J ℚ Y.Lie) :
    M.perMatrix b' =
      (b'.toMatrix b).map (algebraMap ℚ ℂ) * M.perMatrix b := by
  rw [← LinearMap.toMatrix_id_eq_basis_toMatrix]
  have h : LinearMap.id = (𝟙 Y : Y ⟶ Y).lie := rfl
  rw [h, ← perMatrix_map b b' M.isMap_id, id_map_cof,
    P4.Coeff.id_matrix, castInt_one, Matrix.mul_one]

end OneMotive

namespace GS

variable (Y) in
lemma perMatrix_basis (b' : Basis J ℚ Y.Lie) :
    Y.perMatrix b' =
      (b'.toMatrix b).map (algebraMap ℚ ℂ) * Y.perMatrix b :=
  Y.emptyMotive.perMatrix_basis b b'

namespace NatHom

lemma perMatrix_bettiMat (u : Y.HomOver Z ℂ) :
    Z.perMatrix c * u.bettiMat.castInt ℂ =
      LinearMap.toMatrix (Y.lieBasisOver ℂ b) (Z.lieBasisOver ℂ c) u.lie * Y.perMatrix b :=
  (Y.emptyMotive.isMapOver_empty Z.emptyMotive u 0).perMatrix_bettiMat b c

lemma perMatrix_geoMat (u : Y.HomOver Z (AlgebraicClosure ℚ)) :
    Z.perMatrix c * u.geoMat.castInt ℂ =
      (LinearMap.toMatrix (Y.lieBasisOver _ b) (Z.lieBasisOver _ c) u.lie).map qbarComplex *
        Y.perMatrix b :=
  (Y.emptyMotive.isMapOver_empty Z.emptyMotive u 0).perMatrix_geoMat b c

lemma perMatrix_mapOver {K : Type} [CommRing K] [Algebra ℚ K]
    (u : Y.HomOver Z K) (i : K →ₐ[ℚ] ℂ) :
    Z.perMatrix c * (u.mapOver i).bettiMat.castInt ℂ =
      (LinearMap.toMatrix (Y.lieBasisOver _ b) (Z.lieBasisOver _ c) u.lie).map i *
        Y.perMatrix b :=
  (Y.emptyMotive.isMapOver_empty Z.emptyMotive u 0).perMatrix_mapOver b c i

lemma perMatrix_geoMat_mapOver {K : Type} [CommRing K] [Algebra ℚ K]
    (u : Y.HomOver Z K) (i : K →ₐ[ℚ] AlgebraicClosure ℚ) :
    Z.perMatrix c * (u.mapOver i).geoMat.castInt ℂ =
      (LinearMap.toMatrix (Y.lieBasisOver _ b) (Z.lieBasisOver _ c) u.lie).map
        (qbarComplex.comp i) * Y.perMatrix b := by
  rw [perMatrix_geoMat b c, u.mapOver_lie_matrix]
  rfl

lemma perMatrix_cof (u : Y ⟶ Z) :
    Z.perMatrix c * u.cof.matrix.castInt ℂ =
      (LinearMap.toMatrix b c u.lie).map (algebraMap ℚ ℂ) * Y.perMatrix b := by
  rw [cof_matrix, perMatrix_bettiMat b c, baseChange_lie, toMatrix_lieOver]

end NatHom

end GS

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
