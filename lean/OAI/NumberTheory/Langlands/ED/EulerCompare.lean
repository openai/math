module

public import OAI.NumberTheory.Langlands.ED.Euler
public import OAI.NumberTheory.Langlands.ED.Comparison
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Change of variables for Euler polynomials

Comparison along a substitution. Utilities for row changes induced by
index maps, and working at a block split input.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Matrix

variable {d e f g : Type}

section Rows

variable {K : Type} [Zero K]

@[simp] theorem leftRow_inl (x : d → K) (i : d) : leftRow (e := e) x (.inl i) = x i := rfl

@[simp] theorem leftRow_inr (x : d → K) (i : e) : leftRow x (.inr i) = 0 := rfl

@[simp] theorem rightRow_inl (x : e → K) (i : d) : rightRow x (.inl i) = 0 := rfl

@[simp] theorem rightRow_inr (x : e → K) (i : e) : rightRow (d := d) x (.inr i) = x i := rfl

theorem leftRow_add (x y : d → ℂ) :
    leftRow (e := e) (x + y) = leftRow x + leftRow y := by
  funext i; cases i <;> simp

theorem leftRow_smul (c : ℂ) (x : d → ℂ) :
    leftRow (e := e) (c • x) = c • leftRow x := by
  funext i; cases i <;> simp

theorem rightRow_add (x y : e → ℂ) :
    rightRow (d := d) (x + y) = rightRow x + rightRow y := by
  funext i; cases i <;> simp

theorem rightRow_smul (c : ℂ) (x : e → ℂ) :
    rightRow (d := d) (c • x) = c • rightRow x := by
  funext i; cases i <;> simp

end Rows

section Block

variable (W : Matrix d d ℂ) (V : Matrix e e ℂ)

/-- Block sum. -/
def sumMat : Matrix (d ⊕ e) (d ⊕ e) ℂ := fromBlocks W 0 0 V

theorem mat_sum (W : Width d) (V : Width e) :
    (W.sum V).mat = sumMat W.mat V.mat := by
  rw [Width.mat, Width.complex_sum]
  rfl

@[simp] theorem sumMat_zero : sumMat (d := d) (e := e) 0 0 = 0 := by
  simp [sumMat]

theorem sumMat_add (W' : Matrix d d ℂ) (V' : Matrix e e ℂ) :
    sumMat (W + W') (V + V') = sumMat W V + sumMat W' V' := by
  unfold sumMat
  ext i j
  cases i <;> cases j <;> simp

end Block

variable [Fintype d]

section Change

variable (L : Matrix d e GaussRat)

/-- Row action of a substitution. -/
def rowAct : (d → ℂ) →ₗ[ℂ] (e → ℂ) where
  toFun x := x ᵥ* L.map GaussRat.toComplex
  map_add' _ _ := add_vecMul ..
  map_smul' _ _ := smul_vecMul ..

/-- Change of variables from a substitution. -/
def matAct : Matrix d d ℂ →ₗ[ℂ] Matrix e e ℂ where
  toFun W := (L.map GaussRat.toComplex)ᴴ * W * L.map GaussRat.toComplex
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem mat_pull (W : Width d) : (W.pull L).mat = matAct L W.mat := by
  rw [Width.mat, Width.complex_pull]
  rfl

theorem matAct_dir (x y : d → ℂ) :
    matAct L (dir x y) = dir (rowAct L x) (rowAct L y) := by
  rw [matAct, LinearMap.coe_mk, AddHom.coe_mk, dir, mul_vecMulVec, vecMulVec_mul,
    ← star_vecMul]
  rfl

theorem rowAct_apply (x : d → ℂ) : rowAct L x = x ᵥ* L.map GaussRat.toComplex := rfl

theorem rowAct_gauss (x : d → GaussRat) :
    rowAct L (GaussRat.toComplex ∘ x) = GaussRat.toComplex ∘ (x ᵥ* L) := by
  funext i
  simp [rowAct_apply, vecMul, dotProduct]

@[simp] theorem rowAct_row (x : e → GaussRat) :
    rowAct (row x) 1 = GaussRat.toComplex ∘ x := by
  funext i; simp [rowAct_apply, vecMul, dotProduct, row]

@[simp] theorem rowAct_one [DecidableEq d] (x : d → ℂ) :
    rowAct 1 x = x := by simp [rowAct_apply]

@[simp] theorem rowAct_id (x : d → ℂ) : rowAct (markMatrix id) x = x := by
  classical
  rw [markMatrix_id, rowAct_one]

@[simp] theorem rowAct_inl (x : d → ℂ) :
    rowAct (markMatrix (@Sum.inl d e)) x = leftRow x := by
  classical
  funext i; cases i <;> simp [rowAct_apply, vecMul, dotProduct, markMatrix_apply]

@[simp] theorem rowAct_inr (x : d → ℂ) :
    rowAct (markMatrix (@Sum.inr e d)) x = rightRow x := by
  classical
  funext i; cases i <;> simp [rowAct_apply, vecMul, dotProduct, markMatrix_apply]

theorem rowAct_mul [Fintype e] (M : Matrix e f GaussRat) (x : d → ℂ) :
    rowAct (L * M) x = rowAct M (rowAct L x) := by
  rw [rowAct_apply, rowAct_apply, rowAct_apply, vecMul_vecMul, Matrix.map_mul]

@[simp] theorem rowAct_mark_left [Fintype f] (s : d ⊕ f → e) (x : d → ℂ) :
    rowAct (markMatrix s) (leftRow x) = rowAct (markMatrix (s ∘ Sum.inl)) x := by
  rw [← markMatrix_mul, rowAct_mul, rowAct_inl]

@[simp] theorem rowAct_mark_right [Fintype f] (s : f ⊕ d → e) (x : d → ℂ) :
    rowAct (markMatrix s) (rightRow x) = rowAct (markMatrix (s ∘ Sum.inr)) x := by
  rw [← markMatrix_mul, rowAct_mul, rowAct_inr]

@[simp] theorem rowAct_fromBlocks_left [Fintype f] (M : Matrix f g GaussRat) (x : d → ℂ) :
    rowAct (fromBlocks L 0 0 M) (leftRow x) = leftRow (rowAct L x) := by
  funext i; cases i <;> simp [rowAct_apply, vecMul, dotProduct, Fintype.sum_sum_type]

@[simp] theorem rowAct_fromBlocks_right [Fintype f] (M : Matrix f g GaussRat) (x : f → ℂ) :
    rowAct (fromBlocks L 0 0 M) (rightRow x) = rightRow (rowAct M x) := by
  funext i; cases i <;> simp [rowAct_apply, vecMul, dotProduct, Fintype.sum_sum_type]

theorem dxy_matAct {P : Matrix d d ℂ → ℂ} {Q : Matrix e e ℂ → ℂ}
    (h : ∀ W, P W = Q (matAct L W)) (x y : d → ℂ) (W : Matrix d d ℂ) :
    dxy x y P W = dxy (rowAct L x) (rowAct L y) Q (matAct L W) := by
  rw [dxy, h, h, map_add, matAct_dir, dxy]

theorem matAct_inl (W : Matrix d d ℂ) :
    matAct (markMatrix (@Sum.inl d e)) W = sumMat W 0 := by
  classical
  ext i j
  cases i <;> cases j <;> simp [matAct, sumMat, Matrix.mul_apply, markMatrix_apply]

theorem matAct_inr (W : Matrix d d ℂ) :
    matAct (markMatrix (@Sum.inr e d)) W = sumMat 0 W := by
  classical
  ext i j
  cases i <;> cases j <;> simp [matAct, sumMat, Matrix.mul_apply, markMatrix_apply]

theorem dir_left (x y : d → ℂ) :
    dir (leftRow (e := e) x) (leftRow y) = sumMat (dir x y) 0 := by
  rw [← matAct_inl, matAct_dir, rowAct_inl, rowAct_inl]

theorem dir_right (x y : d → ℂ) :
    dir (rightRow (d := e) x) (rightRow y) = sumMat 0 (dir x y) := by
  rw [← matAct_inr, matAct_dir, rowAct_inr, rowAct_inr]

theorem polyMap_sumMat_left (V : Matrix e e ℂ) :
    PolyMap (fun W : Matrix d d ℂ => sumMat W V) := by
  convert (PolyMap.linear (matAct (markMatrix (@Sum.inl d e)))).add (.const (sumMat 0 V)) using 1
  funext W
  rw [matAct_inl, ← sumMat_add, add_zero, zero_add]

theorem polyMap_sumMat_right (W : Matrix e e ℂ) :
    PolyMap (fun V : Matrix d d ℂ => sumMat W V) := by
  convert (PolyMap.linear (matAct (markMatrix (@Sum.inr e d)))).add (.const (sumMat W 0)) using 1
  funext V
  rw [matAct_inr, ← sumMat_add, zero_add, add_zero]

end Change

variable [Fintype e]

/-- Extend a formula on split widths. -/
theorem Poly.extend_split {D : Set (Width d)} {E : Set (Width e)}
    {P : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ} {F : Matrix d d ℂ → Matrix e e ℂ → ℂ}
    (hp : Poly P) (hd : Upper D) (he : Upper E)
    (hl : ∀ V, Poly (fun W => F W V)) (hr : ∀ W, Poly (fun V => F W V))
    (h : ∀ W ∈ D, ∀ V ∈ E, P (W.sum V).mat = F W.mat V.mat) :
    ∀ W V, P (sumMat W V) = F W V := by
  intro W V
  refine congrFun ((hp.comp (polyMap_sumMat_right W)).ext_upper (hr W) he (fun Y hY => ?_)) V
  refine congrFun ((hp.comp (polyMap_sumMat_left Y.mat)).ext_upper (hl Y.mat) hd ?_) W
  intro X hX
  rw [← mat_sum]
  exact h X hX Y hY

variable [Division] {C : Ac} {D : Set (Width d)} {E : Set (Width e)}
variable {A : Diagram d C} {B : Diagram e C} {L : Matrix d e GaussRat}

theorem Compares.isEuler (hc : Compares D A E B L) {k : C → ℝ}
    {P : Matrix d d ℂ → ℂ} {Q : Matrix e e ℂ → ℂ}
    (hk : ∀ ⦃X Y⦄, IsoA X Y → k X = k Y)
    (hd : Upper D) (hp : IsEuler k D A P) (hq : IsEuler k E B Q) :
    ∀ W, P W = Q (matAct L W) := by
  refine congrFun (hp.poly.ext_upper (hq.poly.comp (.linear (matAct L))) hd ?_)
  intro W hw
  rw [hp.eval hw, ← mat_pull, hq.eval (hc.mem W hw), hk (hc.app hw).some]

end OAI.NumberTheory.Langlands.ED
