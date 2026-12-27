module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.KIso
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Effective
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpSingle

/-!
# Sector reading operations

Betti row and column operations. At primary words definitionally
`WOp.prismRow` and `prismCol`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 SharedCat
variable {I J : Type}
variable (x : Wrd I) (j : I) (i : x.ι) (c : Cut ℝ)

/-- Read a Betti coordinate. -/
def rowAt : WOp x 1 :=
  (WAtom.bettiOut x j c).op.comp (WAtom.coeff (I := I) (.base x.ι) 1 (Matrix.single () i 1)).op

/-- Insert at a Betti coordinate. -/
def colAt : WOp 1 x :=
  (WAtom.coeff (I := I) 1 (.base x.ι) (Matrix.single i () 1)).op.comp (WAtom.bettiIn x j c).op

abbrev readRow (x : Wrd Unit) := rowAt x ()
abbrev readCol (x : Wrd Unit) := colAt x ()

@[simp] lemma cost_rowAt : (rowAt x j i c).cost = 0 := by simp [rowAt]
@[simp] lemma cost_colAt : (colAt x j i c).cost = 0 := by simp [colAt]

@[simp] lemma single_rowAt : (rowAt x j i c).Single (.pin j (.infinite ()) c) := by
  simp [rowAt]

@[simp] lemma single_colAt : (colAt x j i c).Single (.pin j (.infinite ()) c) := by
  simp [colAt]

@[simp] lemma rowAt_reaxis (σ : I → J) :
    (rowAt x j i c).reaxis σ = rowAt (x.reaxis σ) (σ j) i c := by
  simp only [rowAt, WAtom.op, reaxis_comp,reaxis_atom, WAtom.reaxis_bettiOut]
  rfl

@[simp] lemma colAt_reaxis (σ : I → J) :
    (colAt x j i c).reaxis σ = colAt (x.reaxis σ) (σ j) i c := by
  simp only [colAt, WAtom.op, reaxis_comp,reaxis_atom, WAtom.reaxis_bettiIn]
  rfl

variable (p : Nat.Primes) (g : I → GQ)
lemma mat_rowAt :
    (rowAt x j i c).mat p g =
      Coord.row ℤ_[p] i * x.coeff.act p (ArchSector.ofRep (g j)).gal := by
  have : Matrix.single () i 1 = Coord.row ℤ i := by
    ext u _; cases u; simp [Matrix.single]
  rw [rowAt, this]
  change (Coord.row ℤ i).castInt _ * _ = _
  rw [Coord.castInt_row]; rfl

lemma mat_colAt :
    (colAt x j i c).mat p g =
      x.coeff.act p (ArchSector.ofRep (g j)).gal⁻¹ * Coord.col ℤ_[p] i := by
  have : Matrix.single i () 1 = Coord.col ℤ i := by
    ext _ u; cases u; simp [Matrix.single, eq_comm]
  rw [colAt, this]
  change _ * (Coord.col ℤ i).castInt _ = _
  rw [Coord.castInt_col]; rfl

lemma mat_row_col (k : x.ι) :
    (rowAt x j i c).mat p g * (colAt x j k c).mat p g = if i = k then 1 else 0 := by
  rw [mat_rowAt,mat_colAt, Matrix.mul_assoc, ← Matrix.mul_assoc (x.coeff.act p _),
    ← map_mul,mul_inv_cancel,map_one,Matrix.one_mul]
  exact Coord.row_col ..

lemma mat_col_row :
    ∑ i, (colAt x j i c).mat p g * (rowAt x j i c).mat p g = 1 := by
  simp_rw [mat_colAt,mat_rowAt, ← Matrix.mul_assoc]
  rw [← Finset.sum_mul]
  simp_rw [Matrix.mul_assoc]
  rw [← Finset.mul_sum, Coord.sum_col_row, Matrix.mul_one]
  erw [← map_mul, inv_mul_cancel, map_one]

lemma mat_row_effective (A : Primary) (a : ℝ) (i k : A.obj.ι) u v :
    ((rowAt (.ins (.plus A) j a) j i c).mat p g *
      (WAtom.effective A j a k).op.mat p g) u v =
      A.obj.act p (ArchSector.ofRep (g j)).gal i k := by
  rw [mat_rowAt]
  simp only [WAtom.op, mat_atom, WAtom.effective_mat]
  rw [Coord.mul_col_apply, Coord.row_mul_apply]; rfl

lemma mat_row_coeff {y : Wrd I} (f : Matrix y.ι x.ι ℤ)
    (hk : x.coeff.IsKEquivariant y.coeff f) (k : y.ι) :
    (rowAt y j k c).mat p g * (WAtom.coeff x y f).op.mat p g =
      ∑ i : x.ι, f k i • (rowAt x j i c).mat p g := by
  rw [mat_rowAt, Matrix.mul_assoc]
  simp only [WAtom.op,mat_atom, WAtom.coeff_mat]
  erw [hk p _ (ArchSector.ofRep (g j)).prop]
  ext a b
  rw [Coord.row_mul_apply, Matrix.mul_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mat_rowAt, Matrix.smul_apply, Coord.row_mul_apply, zsmul_eq_mul]
  rfl

@[simp] lemma readRow_eq (x : Wrd Unit) : readRow x = rowAt x () := rfl
@[simp] lemma readCol_eq (x : Wrd Unit) : readCol x = colAt x () := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOp
