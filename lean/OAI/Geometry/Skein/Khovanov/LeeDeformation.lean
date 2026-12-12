import OAI.Geometry.Skein.Khovanov.Cube
import OAI.Geometry.Skein.Lee.AssociatedGraded

/-!
The Lee saddle matrices give a filtered deformation of the Khovanov differential. Its graded part
recovers the ordinary differential in the dot basis.
-/

/-! Saddle coordinates in the dot basis. -/

namespace OAI.Geometry.Skein.Khovanov

noncomputable section
open Lee
open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix

variable {G : Type} [Fintype G] [DecidableEq G]
variable {p q : Perm G} {i j : G}

namespace LeeFrobenius
open Frobenius

def multiplication : Mx Bool (Bool×Bool) := Matrix.of fun z w => δ z (xor w.1 w.2)

def comultiplication : Mx (Bool×Bool) Bool := Matrix.of fun w z => δ z (!(xor w.1 w.2))

/-- Upper degree part of both matrices. -/
lemma multiplication_gr (u v z : Bool) :
    (if quantumDegree z = quantumDegree u+quantumDegree v+1 then LeeFrobenius.multiplication z
        (u, v) else 0) = Frobenius.multiplication 0 z (u, v) := by
  cases z <;> cases u <;> cases v <;> norm_num [LeeFrobenius.multiplication, quantumDegree, Frobenius.multiplication, δ, unitLabel, dotLabel]

lemma multiplication_support (u v z : Bool) (h : LeeFrobenius.multiplication z (u, v) ≠ 0) :
    quantumDegree z ≤ quantumDegree u+quantumDegree v+1 := by
  cases z <;> cases u <;> cases v <;> norm_num [LeeFrobenius.multiplication, δ, quantumDegree] at *

lemma comultiplication_gr (u v z : Bool) :
    (if quantumDegree u+quantumDegree v = quantumDegree z+1 then LeeFrobenius.comultiplication
        (u, v) z else 0) = Frobenius.comultiplication 0 (u, v) z := by
  cases z <;> cases u <;> cases v <;> norm_num [LeeFrobenius.comultiplication, quantumDegree, Frobenius.comultiplication, δ, unitLabel, dotLabel]

lemma comultiplication_support (u v z : Bool) (h : LeeFrobenius.comultiplication (u, v) z ≠ 0) :
    quantumDegree u+quantumDegree v ≤ quantumDegree z+1 := by
  cases z <;> cases u <;> cases v <;> norm_num [LeeFrobenius.comultiplication, δ, quantumDegree] at *

def basisChange : Mx Bool Bool := Matrix.of fun p b => factor b p

def basisInv : Mx Bool Bool := Matrix.of fun a q => factor (!a) q

lemma basisInv_mul : LeeFrobenius.basisInv * LeeFrobenius.basisChange = 1 := by
  ext a b; rw [Matrix.one_apply]; exact dual a b

def diagonalMul : Mx Bool (Bool×Bool) :=
  Matrix.of fun p y => if y = (p, p) then leeRoot p else 0

lemma diagonalMul_rel :
    LeeFrobenius.diagonalMul * kronecker LeeFrobenius.basisChange LeeFrobenius.basisChange =
      LeeFrobenius.basisChange * multiplication := by
  ext v ⟨a, b⟩; rw [Matrix.mul_apply, Matrix.mul_apply]
  simp [LeeFrobenius.diagonalMul, kronecker, LeeFrobenius.multiplication, LeeFrobenius.basisChange,
      δ]
  rw [ite_eq_left (or_comm.mp (Classical.em (a = b)))]
  exact (mul_assoc _ _ _).symm.trans (convolution a b v)

/-- Dual works by transpose (with complement). -/
lemma diagonalComul_rel :
    LeeFrobenius.diagonalMul.transpose * LeeFrobenius.basisChange =
      kronecker LeeFrobenius.basisChange LeeFrobenius.basisChange * comultiplication := by
  suffices v :
      LeeFrobenius.comultiplication * LeeFrobenius.basisInv =
        kronecker LeeFrobenius.basisInv LeeFrobenius.basisInv *
        LeeFrobenius.diagonalMul.transpose by
    have h :
        kronecker LeeFrobenius.basisChange LeeFrobenius.basisChange *
          kronecker LeeFrobenius.basisInv LeeFrobenius.basisInv = 1 := by
      rw [kronecker, ← mul_kronecker_mul, mul_eq_one_comm.mpr basisInv_mul, one_kronecker_one]
    have i :=
      congrArg (fun k => kronecker LeeFrobenius.basisChange LeeFrobenius.basisChange * k *
          LeeFrobenius.basisChange) v
    rw [Matrix.mul_assoc _ _ LeeFrobenius.basisChange,
        Matrix.mul_assoc LeeFrobenius.comultiplication, basisInv_mul,
      Matrix.mul_one, ← Matrix.mul_assoc _ _ LeeFrobenius.diagonalMul.transpose, h, Matrix.one_mul] at i
    exact i.symm
  ext ⟨a, b⟩ p
  simp [Matrix.mul_apply, LeeFrobenius.basisInv, LeeFrobenius.comultiplication, kronecker,
      LeeFrobenius.diagonalMul, δ]
  rw [ite_eq_left (Classical.em (a = b)), mul_comm _ (leeRoot p), ←mul_assoc, convolution,
    show xor (!a) (!b)=xor a b by cases a <;> cases b<;> rfl]

open OrbitLabels

def tensorBasisChange (p : Perm G) := tensor (Orbit p) LeeFrobenius.basisChange

def merge (w : OrbitMerge p q i j) :=
  (kronecker LeeFrobenius.multiplication (1 : Mx (BinaryLabels w.Untouched)
        (BinaryLabels w.Untouched))).submatrix w.outputLabels w.inputLabels

def split (w : OrbitMerge p q i j) :=
  (kronecker LeeFrobenius.comultiplication (1 : Mx (BinaryLabels w.Untouched)
        (BinaryLabels w.Untouched))).submatrix w.inputLabels w.outputLabels

def diagonalSaddle (p q : Perm G) (i : G) : Mx (Label q) (Label p) :=
  Matrix.of fun y x => if liftLabel p x = liftLabel q y then leeRoot (liftLabel p x i) else 0

lemma norm_rel (w : OrbitMerge p q i j) :
    diagonalSaddle p q i = (kronecker LeeFrobenius.diagonalMul (1 : Mx (BinaryLabels w.Untouched)
          (BinaryLabels w.Untouched))).submatrix w.outputLabels w.inputLabels := by
  ext y x
  simp only [diagonalSaddle, LeeFrobenius.diagonalMul, Matrix.submatrix_apply, Matrix.of_apply,
      kronecker, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : liftLabel p x = liftLabel q y
  · obtain ⟨k, l⟩ := (w.liftLabel_eq_iff_factors x y).mp h
    rw [ite_eq_left h, ite_eq_left k, ite_eq_left l.symm, mul_one]
    exact congrArg leeRoot (congrFun h i)
  rw [ite_eq_right h]
  have h' := w.liftLabel_eq_iff_factors x y
  split_ifs <;> grind

omit [DecidableEq G] in
lemma norm_transpose (p q : Perm G) (i : G) :
    (diagonalSaddle p q i).transpose = diagonalSaddle q p i := by
  ext y x; simp only [diagonalSaddle,Matrix.transpose_apply,Matrix.of_apply]; split_ifs with h <;> first | grind | rw [h]

lemma merge_rel (w : OrbitMerge p q i j) :
    diagonalSaddle p q i * tensorBasisChange p = tensorBasisChange q * LeeFrobenius.merge w := by
  rw [tensorBasisChange, tensorBasisChange, tensor_input w, tensor_output w, norm_rel w,
      LeeFrobenius.merge, submatrix_mul_equiv, submatrix_mul_equiv]
  simp only [kronecker, ←mul_kronecker_mul LeeFrobenius.diagonalMul, one_mul,
      ← mul_kronecker_mul LeeFrobenius.basisChange, mul_one]
  change ((kronecker (LeeFrobenius.diagonalMul*kronecker LeeFrobenius.basisChange
          LeeFrobenius.basisChange) _).submatrix _ _) = _
  rw [diagonalMul_rel]; rfl

lemma split_rel (w : OrbitMerge p q i j) :
    diagonalSaddle q p i * tensorBasisChange q = tensorBasisChange p * LeeFrobenius.split w := by
  rw [tensorBasisChange, tensorBasisChange, tensor_output w, tensor_input w, ←norm_transpose,
      norm_rel w, Matrix.transpose_submatrix,
    show (kronecker LeeFrobenius.diagonalMul (1 : Mx (BinaryLabels w.Untouched) (BinaryLabels w.Untouched))).transpose = kronecker LeeFrobenius.diagonalMul.transpose (1 : Mx (BinaryLabels w.Untouched) (BinaryLabels w.Untouched)).transpose from rfl, LeeFrobenius.split, submatrix_mul_equiv, submatrix_mul_equiv]
  simp only [kronecker, ←mul_kronecker_mul, transpose_one, one_mul, mul_one, diagonalComul_rel]

lemma merge_support (w : OrbitMerge p q i j) (x y)
    (h : LeeFrobenius.merge w y x ≠ 0) : OrbitLabels.degree q y ≤ OrbitLabels.degree p x + 1 := by
  unfold LeeFrobenius.merge at h
  rw [Matrix.submatrix_apply, kronecker, Matrix.kroneckerMap_apply] at h
  have e := eq_of_one_ne_zero _ _ (right_ne_zero_of_mul h)
  have g :=
    multiplication_support (w.inputLabels x).1.1 (w.inputLabels x).1.2 _ (left_ne_zero_of_mul h)
  rw [merged_degree w, input_degree w, e]; linarith

lemma merge_gr (w : OrbitMerge p q i j) (x y) :
    (if OrbitLabels.degree q y = OrbitLabels.degree p x + 1 then LeeFrobenius.merge w y x else 0) =
      OrbitLabels.merge w 0 y x := by
  simp only [LeeFrobenius.merge, OrbitLabels.merge, Matrix.submatrix_apply, kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases e : (w.outputLabels y).2 = (w.inputLabels x).2; swap; simp [e]
  rw [ite_eq_left e, merged_degree w, input_degree w, e]; simp only [mul_one]
  convert multiplication_gr (w.inputLabels x).1.1 (w.inputLabels x).1.2 (w.outputLabels y).1 using 1
  congr 1; ext; omega

lemma split_support (w : OrbitMerge p q i j) (x y)
    (h : LeeFrobenius.split w y x ≠ 0) : OrbitLabels.degree p y ≤ OrbitLabels.degree q x + 1 := by
  unfold LeeFrobenius.split at h
  rw [Matrix.submatrix_apply, kronecker, Matrix.kroneckerMap_apply] at h
  have e := eq_of_one_ne_zero _ _ (right_ne_zero_of_mul h)
  have g :=
    comultiplication_support (w.inputLabels y).1.1 (w.inputLabels y).1.2 _ (left_ne_zero_of_mul h)
  rw [input_degree w, merged_degree w, e]; linarith

lemma split_gr (w : OrbitMerge p q i j) (x y) :
    (if OrbitLabels.degree p y = OrbitLabels.degree q x + 1 then LeeFrobenius.split w y x else 0) =
      OrbitLabels.split w 0 y x := by
  simp only [LeeFrobenius.split, OrbitLabels.split, Matrix.submatrix_apply, kronecker,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases e : (w.inputLabels y).2 = (w.outputLabels x).2; swap; simp [e]
  rw [ite_eq_left e, input_degree w, merged_degree w, e]; simp only [mul_one]
  convert comultiplication_gr (w.inputLabels y).1.1 (w.inputLabels y).1.2 (w.outputLabels x).1 using 1
  congr 1; ext; omega

end LeeFrobenius
namespace OrbitSurgery
open LeeFrobenius OrbitLabels

variable (a : OrbitSurgery p q i j)

def leeSaddle := if h : orbit q i = orbit q j then LeeFrobenius.merge (.mk a h)
  else LeeFrobenius.split (.mk (v := j) a.symm (a.sameOrbit_iff_not.mpr h))

lemma leeSaddle_rel :
    LeeFrobenius.diagonalSaddle p q i * tensorBasisChange p = tensorBasisChange q *
      a.leeSaddle := by
  unfold leeSaddle
  split_ifs
  exacts [merge_rel _, split_rel _]

lemma leeSaddle_support (x y) :
    a.leeSaddle y x ≠ 0 → OrbitLabels.degree q y ≤ OrbitLabels.degree p x + 1 := by
  unfold leeSaddle; split_ifs
  exacts [merge_support _ x y, split_support _ x y]

lemma leeSaddle_gr (x y) :
    (if OrbitLabels.degree q y = OrbitLabels.degree p x + 1 then a.leeSaddle y x else 0) =
      a.saddle 0 y x := by
  unfold leeSaddle OrbitSurgery.saddle
  by_cases h : orbit q i = orbit q j
  · simp only [dite_eq_left h, merge_gr]
  simp only [dite_eq_right h, split_gr]

variable {s : Perm G} {k l : G}

omit [DecidableEq G] in
private lemma diagonalLeeSaddle_comp {x y} (w) (i : liftLabel p x = liftLabel q w)
    (j : liftLabel q w = liftLabel s y) :
    (LeeFrobenius.diagonalSaddle q s k * LeeFrobenius.diagonalSaddle p q l) y x =
      leeRoot (liftLabel p x l) * leeRoot (liftLabel p x k) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single w]
  · unfold LeeFrobenius.diagonalSaddle
    simp only [Matrix.of_apply, ite_eq_left i, ite_eq_left j]
    rw [← i, mul_comm]
  · intro z h k
    unfold LeeFrobenius.diagonalSaddle
    simp only [Matrix.of_apply, ite_eq_right (show ¬ liftLabel p x = liftLabel q z from fun e =>
      k (liftLabel_separates q (e.symm.trans i))), mul_zero]
  intro v; exact (v (mem_univ _)).elim

omit [DecidableEq G] in
private lemma outside {x y}
    (h : ¬ ∃ w, liftLabel p x = liftLabel q w ∧ liftLabel p x = liftLabel s y) :
    (LeeFrobenius.diagonalSaddle q s k * LeeFrobenius.diagonalSaddle p q l) y x = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero; intro w _
  unfold LeeFrobenius.diagonalSaddle
  simp only [Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  exact (h ⟨w, h₂, h₂.trans h₁⟩).elim
  all_goals simp

variable {r : Perm G} (b : OrbitSurgery q s k l) (c : OrbitSurgery p r k l)
  (d : OrbitSurgery r s i j)

include b c d a in
lemma diagonalLeeSaddle_square :
    LeeFrobenius.diagonalSaddle q s k * LeeFrobenius.diagonalSaddle p q i =
      LeeFrobenius.diagonalSaddle r s i * LeeFrobenius.diagonalSaddle p r k := by
  ext y x
  by_cases h : ∃ w, liftLabel p x = liftLabel q w ∧ liftLabel p x = liftLabel s y; swap
  · rw [outside h, outside (fun i => h (SaddleComposition.color_permuted d a i))]
  obtain ⟨u, i, j⟩ := SaddleComposition.color_permuted b c h
  obtain ⟨v, t, _⟩ := h
  rw [diagonalLeeSaddle_comp v t (t.symm.trans j), diagonalLeeSaddle_comp u i (i.symm.trans j),
      mul_comm]

lemma leeSaddle_square : b.leeSaddle * a.leeSaddle = d.leeSaddle * c.leeSaddle := by
  have v :=
    congrArg (fun k : Mx (Label s) (Label p) => k * tensorBasisChange p)
      (diagonalLeeSaddle_square a b c d)
  rw [Matrix.mul_assoc, a.leeSaddle_rel, ← Matrix.mul_assoc, b.leeSaddle_rel, Matrix.mul_assoc,
    Matrix.mul_assoc (LeeFrobenius.diagonalSaddle r s i), c.leeSaddle_rel, ← Matrix.mul_assoc (LeeFrobenius.diagonalSaddle r s i),
    d.leeSaddle_rel, Matrix.mul_assoc] at v
  have ik : tensor (Orbit s) basisInv * tensorBasisChange s = 1 := by rw [LeeFrobenius.tensorBasisChange, product, basisInv_mul,tensor_one]
  exact (show _ from by
    rw [← Matrix.one_mul (b.leeSaddle * _), ← Matrix.one_mul (d.leeSaddle * _), ←ik,
      Matrix.mul_assoc, Matrix.mul_assoc, v] )

end OrbitSurgery

end

end OAI.Geometry.Skein.Khovanov

namespace OAI.Geometry.Skein.Khovanov

open Function Equiv Equiv.Perm Matrix Finset
open scoped BigOperators Matrix
noncomputable section

variable {G : Type} [Fintype G] [DecidableEq G] {n : ℕ} (C : Cube G n)
namespace Cube
open Signs

variable {r s w : Resolution n}

/-- Prescribed sign for the `h`-differential. -/
def leeEdgeBlock (i : Fin n) (r s : Resolution n) : C.BlockMatrix r s :=
  if p : Step r s i then edgeSign s i • (C.surgeryOfStep i p).leeSaddle else 0

def leeEdgeMap (i) := C.assemble (leeEdgeBlock C i)

def leeDifferential := ∑ i, C.leeEdgeMap i

lemma block_leeEdgeMap {i} : block C r s (C.leeEdgeMap i) = C.leeEdgeBlock i r s := rfl

lemma leePathBlock (i j : Fin n) (h : Step w s i) (k : Step r w j) :
    C.block r s (C.leeEdgeMap j * C.leeEdgeMap i) = (edgeSign w j*edgeSign s i) •
      ((C.surgeryOfStep j k).leeSaddle*(C.surgeryOfStep i h).leeSaddle) := by
  rw [block_mul, sum_eq_single w, block_leeEdgeMap, block_leeEdgeMap, leeEdgeBlock, leeEdgeBlock,
      dite_eq_left h, dite_eq_left k, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  · intro t u v; rw [block_leeEdgeMap (C := C) (r := t), leeEdgeBlock, dite_eq_right (fun e => v (e.2.trans h.2.symm)), Matrix.mul_zero]
  intro t; exact (t (mem_univ _)).elim

lemma no_leePathBlock (i j : Fin n) (e : ¬ ∃ w, Step w s i ∧ Step r w j) :
    C.block r s (C.leeEdgeMap j*C.leeEdgeMap i) = 0 := by
  rw [block_mul]; refine Finset.sum_eq_zero fun w _ => ?_; rw [block_leeEdgeMap, block_leeEdgeMap]; unfold leeEdgeBlock
  split_ifs with f g g <;> first | rw [Matrix.zero_mul] | rw [Matrix.mul_zero] | exact (e ⟨w,g,f⟩).elim

lemma lee_anticommute (i j : Fin n) :
    C.leeEdgeMap j * C.leeEdgeMap i = -(C.leeEdgeMap i * C.leeEdgeMap j) := by
  apply C.block_ext; intro r s; rw [block, block, submatrix_neg]; change C.block r s (C.leeEdgeMap j*C.leeEdgeMap i) = -(C.block r s (C.leeEdgeMap i*C.leeEdgeMap j))
  by_cases m : ∃ w, Step w s i ∧ Step r w j; swap
  · rw [no_leePathBlock C i j m, no_leePathBlock C j i (fun h => ?_), neg_zero]; obtain ⟨w, h, g⟩ := h
    exact m ⟨insert i s, (exchange j i h g).2⟩
  obtain ⟨w, h, g⟩ := m; obtain ⟨d, H, K⟩ := exchange i j h g
  rw [C.leePathBlock i j h g, C.leePathBlock j i H K, OrbitSurgery.leeSaddle_square
      (C.surgeryOfStep i h) (C.surgeryOfStep j g) (C.surgeryOfStep j H) (C.surgeryOfStep i K),
    show w = (insert i s) from h.2, Signs.switched h.1 H.1 d, neg_smul]

lemma lee_square : C.leeDifferential*C.leeDifferential = 0 := by
  have m : C.leeDifferential*C.leeDifferential = -(C.leeDifferential*C.leeDifferential) := by
    unfold leeDifferential
    rw (occs := .pos [1]) [Matrix.mul_sum]
    conv_rhs => rw [Matrix.sum_mul]
    simp only [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => lee_anticommute C i j
  -- Use characteristic zero.
  have h : (2:ℂ) • (C.leeDifferential*C.leeDifferential)=0 := by rw [two_smul _]; rw (occs:=.pos [1]) [m]; rw [neg_add_cancel]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

end Cube
open Lee.Khovanov
namespace NormalizedCube
variable {C} (T : NormalizedCube C)

def gradedBasis : GradedBasis where
 Index := C.State
 finiteIndex := inferInstance
 decEqIndex := Classical.decEq _
 degree := T.gr

def reesComplex : FilteredComplex where
  __ := T.gradedBasis
  d := C.leeDifferential
  d_sq_zero := C.lee_square
  weighted := by
    rintro ⟨r, x⟩ ⟨s, y⟩ h
    rw [Cube.leeDifferential, Matrix.sum_apply] at h
    obtain ⟨i, _, h⟩ := exists_ne_zero_of_sum_ne_zero h
    change C.leeEdgeBlock i r s x y ≠ 0 at h
    unfold Cube.leeEdgeBlock at h
    split at h; swap; exact (h rfl).elim
    rename_i e
    rw [Matrix.smul_apply, smul_eq_mul] at h
    have v := (C.surgeryOfStep i e).leeSaddle_support _ _ (right_ne_zero_of_mul h)
    have k := congrArg Finset.card e.2; rw [card_insert_of_notMem e.1] at k
    dsimp only [GradedBasis.h, GradedBasis.q, gradedBasis, gr, δ]
    constructor <;> omega

theorem rees_grade :
    T.reesComplex.gradedDifferential = C.differential := by
  ext ⟨r, x⟩ ⟨s, y⟩
  change (if (T.gr ⟨r, x⟩).2 = (T.gr ⟨s, y⟩).2 + 0 then C.leeDifferential _ _ else 0) = _
  rw [Cube.leeDifferential, Cube.differential, Matrix.sum_apply, Matrix.sum_apply, add_zero]
  suffices ∀ i,
      (if (T.gr ⟨r, x⟩).2 = (T.gr ⟨s, y⟩).2 then C.leeEdgeMap i ⟨r, x⟩ ⟨s, y⟩ else 0)
          = C.edgeMap i ⟨r, x⟩ ⟨s, y⟩ by
    simp_rw [← this]; split <;> simp [*]
  intro i
  change (if (T.gr ⟨r, x⟩).2 = (T.gr ⟨s, y⟩).2 then C.leeEdgeBlock i r s x y else 0)
    = C.edgeBlock i r s x y
  unfold Cube.leeEdgeBlock Cube.edgeBlock
  by_cases e : Cube.Step r s i; swap; simp [e]
  rw [dite_eq_left e, dite_eq_left e, Matrix.smul_apply, Matrix.smul_apply,
       ← (C.surgeryOfStep i e).leeSaddle_gr]
  have t := congrArg Finset.card e.2
  rw [card_insert_of_notMem e.1] at t
  have h : (T.gr ⟨r, x⟩).2 = (T.gr ⟨s, y⟩).2 ↔
      OrbitLabels.degree _ x=OrbitLabels.degree _ y+1 := by unfold gr; dsimp only; omega
  simp only [h]
  split <;> simp

lemma rees_boundary_eq (x) : T.reesComplex.differential x = boundary C x := by
  unfold FilteredComplex.differential boundary
  rw [T.rees_grade]; rfl

lemma mem_cycles_iff (j : Skein.Bidegree) (x : Space C) :
    x ∈ T.cycles j ↔ T.reesComplex.Cycle j x := by
  unfold FilteredComplex.Cycle; erw [rees_boundary_eq]
  exact and_comm

def toReesHomology (j : Skein.Bidegree) : T.homology j →ₗ[ℂ] T.reesComplex.homology j :=
  (T.boundaries j).liftQ ((T.reesComplex.cls.comp (T.cycles j).subtype).codRestrict
      (T.reesComplex.homology j) (fun x =>
    (T.reesComplex.mem_homology_iff).mpr ⟨x.val,(T.mem_cycles_iff ..).mp x.prop,rfl⟩)) (by
      intro x e
      obtain ⟨y, _, h⟩ := (T.mem_boundaries _).mp e
      change _ = 0
      exact Subtype.ext (congrArg T.reesComplex.cls ((T.rees_boundary_eq y).trans h).symm |>.trans (T.reesComplex.cls_D _)))

def reesEquiv (j : Skein.Bidegree) : T.homology j ≃ₗ[ℂ] T.reesComplex.homology j :=
  LinearEquiv.ofBijective (T.toReesHomology j)
    ⟨LinearMap.ker_eq_bot.mp <| (LinearMap.ker_eq_bot').mpr (by
      intro x h
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      have i := (T.mem_cycles_iff ..).mp x.prop
      obtain ⟨y, w, e⟩ := T.reesComplex.bound i.1 (congrArg Subtype.val h)
      exact Submodule.Quotient.mk_eq_zero _|>.mpr ⟨y, w, (T.rees_boundary_eq _).symm.trans e⟩),
    fun y => by
      obtain ⟨x, w, e⟩ := T.reesComplex.mem_homology_iff.mp y.prop
      exact ⟨T.toClass ⟨x, (T.mem_cycles_iff ..).mpr w⟩, Subtype.ext e⟩⟩

lemma reesEquiv_class {j} (x : T.cycles j) :
    (T.reesEquiv j (T.toClass x)).val = T.reesComplex.cls x.val := rfl

end NormalizedCube

end

end OAI.Geometry.Skein.Khovanov
