module
public import OAI.NumberTheory.BirchSwinnertonDyer.Eval
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WW.Weave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ballast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro

/-!
# Coefficient operation macros

* `WOp.weave`: coordinate permutation
* `WOp.cutoff`: cutoff change in the indicated direction
* `WOp.reverse`: compensated reverse cutoff change
* `WOp.ev`, `WOp.coev`: duality maps
* `WOp.mate`: dual operation
* `WOp.tranSign`: transport for either sign
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open P2 SharedCat
open scoped Kronecker _root_.Matrix

variable {I J : Type}
variable {x y : Wrd I} (a : Letter) (i : I) (c d : ℝ) (w : WW.Weave x y)
variable (p : Nat.Primes) (g : I → GQ) (σ : I → J)

namespace WOp

def weave (w : WW.Weave x y) : WOp x y :=
  (WAtom.coeff _ _ w.mat).op

def cutoff (a : Letter) (i : I) (c d : ℝ) : WOp (.ins a i c) (.ins a i d) :=
  (WAtom.coeff _ _ 1).op

@[simp] lemma keys_weave : (weave w).keys = [.glob] := rfl
@[simp] lemma keys_cutoff : (cutoff a i c d).keys = [.glob] := rfl

@[simp] lemma fee_weave : (weave w).fee = [] := rfl
@[simp] lemma fee_cutoff : (cutoff a i c d).fee = [] := rfl

@[simp] lemma cost_weave : (weave w).cost = 0 := rfl
@[simp] lemma cost_cutoff : (cutoff a i c d).cost = 0 := rfl

@[simp] lemma mat_weave : (weave w).mat p g = w.mat.castInt _ := rfl
@[simp] lemma mat_cutoff : (cutoff a i c d).mat p g = 1 := Matrix.castInt_one ..

@[simp] lemma reaxis_weave :
    (weave w).reaxis σ = weave (w.reaxis σ) := rfl
@[simp] lemma reaxis_cutoff :
    (cutoff a i c d).reaxis σ = cutoff a (σ i) c d := rfl

end WOp

namespace WW.Weave

variable {R : Type*} [Ring R]

lemma cast_mat :
    w.mat.castInt R = (MIso.perm R w.e.symm).val := map_mat ..

lemma cast_mat_mul {k : Type*} (M : Matrix x.ι k R) :
    w.mat.castInt R * M = M.submatrix w.e.symm id := by
  rw [cast_mat, MIso.val_perm_mul]

lemma mul_cast_mat {k : Type*} (M : Matrix k y.ι R) :
    M * w.mat.castInt R = M.submatrix id w.e := by
  rw [cast_mat, ← MIso.symm_perm, MIso.val_symm, MIso.mul_inv_perm]

end WW.Weave

namespace WOp

variable (x)

def ev : WOp (x.dual * x) 1 := (WAtom.coeff _ _ (Matrix.evalMat ℤ x.ι)).op

def coev : WOp 1 (x * x.dual) := (WAtom.coeff _ _ (Matrix.coevalMat ℤ x.ι)).op

@[simp] lemma keys_ev : (ev x).keys = [.glob] := rfl
@[simp] lemma keys_coev : (coev x).keys = [.glob] := rfl
@[simp] lemma fee_ev : (ev x).fee = [] := rfl
@[simp] lemma fee_coev : (coev x).fee = [] := rfl
@[simp] lemma cost_ev : (ev x).cost = 0 := rfl
@[simp] lemma cost_coev : (coev x).cost = 0 := rfl

@[simp] lemma mat_ev : (ev x).mat p g = Matrix.evalMat ℤ_[p] x.ι :=
  Matrix.cast_evalMat ..
@[simp] lemma mat_coev : (coev x).mat p g = Matrix.coevalMat ℤ_[p] x.ι :=
  Matrix.cast_coevalMat ..

variable {x} (f : WOp x y)

open WW.Weave

/-- Mate by evaluation-coevaluation. -/
def mate : WOp y.dual x.dual :=
  (weave (rUnit _).symm).comp <|
    ((coev x).left _).comp <|
      (weave (assoc ..).symm).comp <|
        ((f.left _).right _).comp <|
          ((ev y).right _).comp <|
            weave (lUnit _)

@[simp] lemma keys_mate :
    f.mate.keys = [.glob,.glob,.glob] ++ f.keys ++ [.glob,.glob] := by simp [mate]
@[simp] lemma fee_mate : f.mate.fee = f.fee := by simp [mate]
@[simp] lemma cost_mate : f.mate.cost = f.cost := by simp [mate]

@[simp] lemma mat_mate : f.mate.mat p g = (f.mat p g)ᵀ := by
  simp only [mate, mat_comp, mat_weave, mat_right, mat_left, mat_ev, mat_coev]
  rw [Matrix.mul_assoc, Matrix.mul_assoc ((lUnit x.dual).mat.castInt _),
    ← Matrix.mul_kronecker_mul, mul_one, cast_mat_mul,
    mul_cast_mat (assoc y.dual x x.dual).symm, mul_cast_mat (rUnit y.dual).symm]
  ext r s
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply]

  let Ey : Matrix y.ι y.ι ℤ_[p] := 1
  let Ex : Matrix x.ι x.ι ℤ_[p] := 1
  change ∑ t : y.ι × x.ι × x.ι,
      (Matrix.evalMat ℤ_[p] y.ι * (Ey ⊗ₖ f.mat p g)) () (t.1,t.2.1) * Ex r t.2.2 *
        (Ey t.1 s * Matrix.coevalMat ℤ_[p] x.ι t.2 ()) =
      f.mat p g s r
  simp [Ex, Ey, Matrix.one_apply, Fintype.sum_prod_type]

variable (A : Primary) (j : I) (e : Cut Seam) (w : Bool) (P : Pole)

/-- Transport of either sign from `j` to `i`, seam with first endpoint `i`.
`w = true` pays at `i`. For the dual sign we use the opposite seam. -/
def tranSign (a : Letter) (i j : I) (ci cj : ℝ) (e : Cut Seam)
    (w : Bool) (P : Pole) :
    WOp (.ins a j cj) (.ins a i ci) :=
  match a with
  | ⟨A, false⟩ => (WAtom.tran A i j ci cj e w P).op
  | ⟨A, true⟩ => (WAtom.tran A j i cj ci (revCut e) (!w) P).op.mate

lemma tranSign_plus :
    tranSign (.plus A) i j c d e w P = (WAtom.tran A i j c d e w P).op := rfl

lemma tranSign_minus :
    tranSign (.minus A) i j c d e w P =
      (WAtom.tran A j i d c (revCut e) (!w) P).op.mate := rfl

@[simp] lemma fee_tranSign :
    (tranSign a i j c d e w P).fee = [(if w then i else j, P, 0)] := by
  rcases a with ⟨A,_|_⟩ <;> cases w <;> rfl

@[simp] lemma cost_tranSign :
    (tranSign a i j c d e w P).cost =
      LegTwist.unary (if w then i else j) P := by simp [cost_eq]

lemma keys_tranSign_plus :
    (tranSign (.plus A) i j c d e w P).keys = [.edge i j e] := rfl

lemma keys_tranSign_minus :
    (tranSign (.minus A) i j c d e w P).keys =
      [.glob,.glob,.glob,.edge j i (revCut e),.glob,.glob] := rfl

@[simp] lemma mat_tranSign :
    (tranSign a i j c d e w P).mat p g = a.coeff.act p (g i / g j) := by
  rcases a with ⟨A,_|_⟩
  · rfl
  · change (WAtom.tran A j i d c (revCut e) (!w) P).op.mate.mat p g =
      A.obj.dual.act p (g i / g j)
    rw [mat_mate, Coeff.dual_act, inv_div]
    rfl

@[simp] lemma reaxis_tranSign :
    (tranSign a i j c d e w P).reaxis σ = tranSign a (σ i) (σ j) c d e w P := by
  rcases a with ⟨A,_|_⟩ <;> cases w <;> rfl

end WOp

namespace WOp

def reverse (a : Letter) (i : I) (c d : ℝ) :
    WOp (Wrd.ins a i d * a.ballast.focus i d)
        (Wrd.ins a i c * a.ballast.focus i c) :=
  (WAtom.coeff _ _ 1).op

@[simp] lemma keys_reverse : (reverse a i c d).keys = [.glob] := rfl
@[simp] lemma fee_reverse : (reverse a i c d).fee = [] := rfl
@[simp] lemma cost_reverse : (reverse a i c d).cost = 0 := rfl

@[simp] lemma mat_reverse : (reverse a i c d).mat p g = 1 := Matrix.castInt_one ..

end WOp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
