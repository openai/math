module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WOpCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ArchSector.Rep

/-!
# Syntax for common coefficient operations

Availability of these operations, in sensors and in the integral
model, will be subject to hypotheses. Here we give common names for
the corresponding atoms, which are merely syntax.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open P2 SharedCat
open scoped Kronecker

variable {I J : Type}

namespace WAtom
variable {x y : Wrd I}

abbrev op (a : WAtom x y) := WOp.atom a

@[simp] lemma op_eq (a : WAtom x y) : a.op = WOp.atom a := rfl

/-- A global operation with a matrix over ℤ and zero fee.
E.g., change of cutoff (primary, increasing) is a case with `M = 1`. -/
@[simps] def coeff (x y : Wrd I) (M : Matrix y.ι x.ι ℤ) : WAtom x y where
  key := .glob
  fee := []
  mat _ _ := M.castInt _

/-- An integral scalar on archimedean sectors. -/
@[simps] def archWeight (x : Wrd I) (i : I) (s : Cut ℝ) (φ : ArchSector → ℤ) :
    WAtom x x where
  key := .pin i (.infinite ratInf) s
  fee := []
  mat _ g := φ (.ofRep g) • 1

/-- Read in the Betti frame at axis `i`. Used when `x.axes ⊆ {i}`. -/
@[simps] def bettiOut (x : Wrd I) (i : I) (s : Cut ℝ) :
    WAtom x (.base x.ι) where
  key := .pin i (.infinite ratInf) s
  fee := []
  mat p g := x.coeff.act p (ArchSector.ofRep g).gal

/-- Inverse: insert by the Betti frame at axis `i`. -/
@[simps] def bettiIn (x : Wrd I) (i : I) (s : Cut ℝ) :
    WAtom (.base x.ι) x where
  key := .pin i (.infinite ratInf) s
  fee := []
  mat p g := x.coeff.act p ((ArchSector.ofRep g).gal⁻¹)

/-- Transport of a primary from `j` to `i`, paying pole `P` at the chosen endpoint. -/
@[simps] def tran (A : Primary) (i j : I) (ci cj : ℝ) (e : Cut Seam)
    (atFirst : Bool) (P : Pole) :
    WAtom (.ins (.plus A) j cj) (.ins (.plus A) i ci) where
  key := .edge i j e
  fee := [(if atFirst then i else j, P, 0)]
  mat p g := A.obj.act p g

variable (x y z : Wrd I) (M : Matrix y.ι x.ι ℤ)
  (i j : I) (s : Cut ℝ) (φ : ArchSector → ℤ)
  (A : Primary) (ci cj : ℝ) (e : Cut Seam) (b : Bool) (P : Pole)
  (f : I → J)

@[simp] lemma cost_coeff : (coeff x y M).cost = 0 := rfl

@[simp] lemma wf_coeff : (coeff x y M).WF := by
  simp [WF]

@[simp] lemma reaxis_coeff :
    (coeff x y M).reaxis f = coeff (x.reaxis f) (y.reaxis f) M := by
  rfl

@[simp] lemma cost_archWeight : (archWeight x i s φ).cost = 0 := rfl

@[simp] lemma wf_archWeight : (archWeight x i s φ).WF := by
  simp [WF]

@[simp] lemma reaxis_archWeight :
    (archWeight x i s φ).reaxis f = archWeight (x.reaxis f) (f i) s φ := by
  rfl

@[simp] lemma cost_bettiOut : (bettiOut x i s).cost = 0 := rfl

@[simp] lemma wf_bettiOut : (bettiOut x i s).WF := by
  simp [WF]

@[simp] lemma reaxis_bettiOut :
    (bettiOut x i s).reaxis f = bettiOut (x.reaxis f) (f i) s := by
  apply WAtom.ext
  · rfl
  · rfl
  · funext p g; exact (x.coeff_act_reaxis ..).symm

@[simp] lemma cost_bettiIn : (bettiIn x i s).cost = 0 := rfl

@[simp] lemma wf_bettiIn : (bettiIn x i s).WF := by
  simp [WF]

@[simp] lemma reaxis_bettiIn :
    (bettiIn x i s).reaxis f = bettiIn (x.reaxis f) (f i) s := by
  apply WAtom.ext
  · rfl
  · rfl
  · funext p g; exact (x.coeff_act_reaxis ..).symm

@[simp] lemma cost_tran :
    (tran A i j ci cj e b P).cost = LegTwist.unary (if b then i else j) P := by
  simp [cost]

@[simp] lemma wf_tran :
    (tran A i j ci cj e b P).WF ↔
    (i ≠ j ∧ (e : Seam).Compact) ∧ 0 ≤ P ∧ P.IsPin := by
  simp [WF]

@[simp] lemma reaxis_tran :
    (tran A i j ci cj e b P).reaxis f = tran A (f i) (f j) ci cj e b P := by
  cases b <;> rfl

lemma left_coeff :
    (coeff x y M).left z = coeff (z*x) (z*y) ((1 : Matrix z.ι z.ι ℤ) ⊗ₖ M) := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [left_mat, coeff_mat, coeff_mat, Matrix.castInt_kronecker, Matrix.castInt_one]

lemma right_coeff :
    (coeff x y M).right z = coeff (x*z) (y*z) (M ⊗ₖ (1 : Matrix z.ι z.ι ℤ)) := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [right_mat, coeff_mat, coeff_mat, Matrix.castInt_kronecker, Matrix.castInt_one]

lemma left_archWeight :
    (archWeight x i s φ).left z = archWeight (z*x) i s φ := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [left_mat, archWeight_mat, archWeight_mat,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]

lemma right_archWeight :
    (archWeight x i s φ).right z = archWeight (x*z) i s φ := by
  refine WAtom.ext rfl rfl ?_
  funext p g
  rw [right_mat, archWeight_mat, archWeight_mat,
    Matrix.smul_kronecker, Matrix.one_kronecker_one]

variable (p : Nat.Primes) (g h : GQ)

@[simp] lemma bettiOut_in :
    (bettiOut x i s).mat p g * (bettiIn x i s).mat p g = 1 := by
  rw [bettiOut_mat, bettiIn_mat, ← map_mul ((WW.coeff x).act p), mul_inv_cancel, map_one]

@[simp] lemma bettiIn_out :
    (bettiIn x i s).mat p g * (bettiOut x i s).mat p g = 1 := by
  rw [bettiOut_mat, bettiIn_mat, ← map_mul ((WW.coeff x).act p), inv_mul_cancel, map_one]

lemma bettiOut_tran (s' : Cut ℝ) :
    (bettiOut (.ins (.plus A) i ci) i s).mat p g * (tran A i j ci cj e b P).mat p (g/h) =
    (if Common.gaussChar (g/h) = 1 then 1 else A.obj.conj).castInt _ *
      (bettiOut (.ins (.plus A) j cj) j s').mat p h := by
  simp only [bettiOut_mat, tran_mat, WW.coeff_ins, Letter.coeff_plus]
  rw [← map_mul (A.obj.act p), ArchSector.ofRep_div, map_mul (A.obj.act p), ArchSector.reflect]
  split
  · rw [map_one, Matrix.castInt_one]
  · rw [Coeff.act_conj]

end WAtom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
