module

public import OAI.MathematicalPhysics.NewtonianGravity.Space
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic

/-!
# The center variables

Grouping canonical pairs in Papers I–III. `Center d` models the relative angular variables
(or a product of other pairs), of dimension `2*(d−1)`.

* In the plane `Center 2` is definitionally `Pair`.
* In space `Center 3` is definitionally `Pair × Pair` (east then north).
* `Center.toQP d` regroups as two vectors (e.g., stereo coordinate and cotangent).

Also: the center symplectic form, and momentum scaling.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity

/-- One canonical pair (position, momentum). -/
abbrev Pair := ℝ × ℝ

namespace Center

/-- Implement the two low-dimensional coincidences by cases. -/
structure Rep where
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]

attribute [instance] Rep.normedAddCommGroup Rep.normedSpace Rep.finiteDimensional

abbrev standardRep (n : ℕ) : Rep := ⟨V n × V n⟩

/-- Reduction only depends on dimension. Use the plain vector-pair type in other dimensions. -/
abbrev rep (d : ℕ) : Rep :=
  Nat.casesOn d (standardRep 0) fun d =>
  Nat.casesOn d (standardRep 0) fun d =>
  Nat.casesOn d ⟨Pair⟩ fun d =>
  Nat.casesOn d ⟨Pair × Pair⟩ fun k => standardRep (k + 3)

end Center

/-- The `d-1` relative angular pairs. -/
abbrev Center (d : ℕ) := (Center.rep d).carrier

namespace Center

def one : ℝ ≃L[ℝ] V 1 :=
  ((EuclideanSpace.equiv (Fin 1) ℝ).trans (.piUnique ℝ (fun _ => ℝ))).symm

def two : Pair ≃L[ℝ] V 2 :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).trans (.piFinTwo ℝ (fun _ => ℝ))).symm

/-- Coordinates in the order all q's, all p's. -/
def toQP : (d : ℕ) → Center d ≃L[ℝ]
    (V (d - 1) × V (d - 1))
  | 0 => .refl _ _
  | 1 => .refl _ _
  | 2 => one.prodCongr one
  | 3 => (ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ).trans (two.prodCongr two)
  | _ + 4 => .refl _ _

/-- Position coordinates. -/
def qq (d : ℕ) : Center d →L[ℝ] V (d - 1) :=
  (ContinuousLinearMap.fst ..).comp (toQP d).toContinuousLinearMap

/-- Momentum coordinates. -/
def pp (d : ℕ) : Center d →L[ℝ] V (d - 1) :=
  (ContinuousLinearMap.snd ..).comp (toQP d).toContinuousLinearMap

theorem toQP_eq (d) (x : Center d) : toQP d x = (qq d x, pp d x) := rfl

@[simp]
theorem toQP_pair (d) (x : Center d) :
    (toQP d).symm (qq d x, pp d x) = x :=
  (toQP d).symm_apply_apply x

@[simp]
theorem qq_symm (d) (y) : qq d ((toQP d).symm y) = y.1 :=
  congrArg Prod.fst ((toQP d).apply_symm_apply y)

@[simp]
theorem pp_symm (d) (y) : pp d ((toQP d).symm y) = y.2 :=
  congrArg Prod.snd ((toQP d).apply_symm_apply y)

theorem ext {d} {x y : Center d} (hq : qq d x = qq d y) (hp : pp d x = pp d y) :
    x = y :=
  (toQP d).injective (Prod.ext hq hp)

@[simp] theorem qq_2_0 (x : Center 2) : qq 2 x 0 = x.1 := rfl
@[simp] theorem qq_3_0 (x : Center 3) : qq 3 x 0 = x.1.1 := rfl
@[simp] theorem qq_3_1 (x : Center 3) : qq 3 x 1 = x.2.1 := rfl
@[simp] theorem pp_2_0 (x : Center 2) : pp 2 x 0 = x.2 := rfl
@[simp] theorem pp_3_0 (x : Center 3) : pp 3 x 0 = x.1.2 := rfl
@[simp] theorem pp_3_1 (x : Center 3) : pp 3 x 1 = x.2.2 := rfl

/-! ## Momentum scaling -/

def scaleP (d : ℕ) (a : ℝ) : Center d →L[ℝ] Center d :=
  (toQP d).symm.toContinuousLinearMap.comp ((qq d).prod (a • pp d))

variable {d : ℕ}

lemma scaleP_apply (a : ℝ) (x : Center d) :
    scaleP d a x = (toQP d).symm (qq d x, a • pp d x) := rfl

@[simp] lemma qq_scaleP (a : ℝ) (x : Center d) : qq d (scaleP d a x) = qq d x := qq_symm ..

@[simp] lemma pp_scaleP (a : ℝ) (x : Center d) : pp d (scaleP d a x) = a • pp d x := pp_symm ..

@[simp] lemma scaleP_one (d : ℕ) : scaleP d 1 = 1 := by
  ext x
  simp [scaleP_apply]

lemma scaleP_mul (d : ℕ) (a b : ℝ) :
    scaleP d (a * b) = scaleP d a * scaleP d b := by
  ext x
  apply Center.ext <;> simp [mul_smul]

lemma scaleP_two (a : ℝ) (x : Center 2) :
    scaleP 2 a x = (x.1, a * x.2) := rfl

lemma scaleP_three (a : ℝ) (x : Center 3) :
    scaleP 3 a x = ((x.1.1, a * x.1.2), (x.2.1, a * x.2.2)) := rfl

end Center

/-! ## Symplectic form -/

open Center Symp
open scoped RealInnerProductSpace

/-- Sum of pair forms. -/
def centerForm : (d : ℕ) → Bil (Center d)
  | 0 | 1 => canon (V 0)
  | 2 => canon ℝ
  | 3 => prodForm (canon ℝ) (canon ℝ)
  | n + 4 => canon (V (n + 3))

lemma centerForm_two : centerForm 2 = canon ℝ := rfl

lemma centerForm_three : centerForm 3 = prodForm (canon ℝ) (canon ℝ) := rfl

lemma centerForm_apply (d) (x y : Center d) :
    centerForm d x y = ⟪qq d x, pp d y⟫ - ⟪qq d y, pp d x⟫ := by
  match d with
  | 2 =>
    rw [centerForm_two, canon_apply]
    simp [PiLp.inner_apply]
    rfl
  | 3 =>
    rw [centerForm_three, prodForm_apply, canon_apply, canon_apply]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    rw [← add_sub_add_comm]
    rfl
  | 0 | 1 | n + 4 => exact canon_apply _ x y

lemma Center.preserves_toQP (d) :
    Preserves (centerForm d) (canon _) (toQP d).toContinuousLinearMap := by
  intro x y
  rw [centerForm_apply, canon_apply]
  rfl

lemma isSymp_centerForm (d) : IsSymp (centerForm d) := by
  rw [← (preserves_toQP d).pull_eq]
  exact (isSymp_canon _).pull (toQP d).bijective

lemma finrank_center (d) : Module.finrank ℝ (Center d) = 2 * (d - 1) := by
  rw [(toQP d).toLinearEquiv.finrank_eq, Module.finrank_prod]
  simp [two_mul]

end OAI.MathematicalPhysics.NewtonianGravity
