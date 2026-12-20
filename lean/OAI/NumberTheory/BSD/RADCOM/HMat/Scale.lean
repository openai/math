module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Mask
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support

/-!
# Scaling a coordinate block
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
namespace QMat

variable {ι κ γ : Type}

def rowsScale (s : Set ι) (r : ℚ) (A : QMat ι κ) : QMat ι κ :=
  A.rowsOn sᶜ + r • A.rowsOn s

def colsScale (t : Set κ) (r : ℚ) (A : QMat ι κ) : QMat ι κ :=
  A.colsOn tᶜ + r • A.colsOn t

variable (s : Set ι) (t : Set κ) (u : Set γ) (r : ℚ) (A : QMat ι κ) (B : QMat κ γ)

theorem rowsScale_mul : (A * B).rowsScale s r = A.rowsScale s r * B := by
  simp only [rowsScale, rowsOn_mul, add_mul, ← Rat.cast_smul_eq_qsmul ℝ, smul_mul]

theorem colsScale_mul : (A * B).colsScale u r = A * B.colsScale u r := by
  simp only [colsScale, colsOn_mul, mul_add, ← Rat.cast_smul_eq_qsmul ℝ, mul_smul]

theorem mul_rowsScale : A * B.rowsScale t r = A.colsScale t r * B := by
  simp only [rowsScale, colsScale, mul_add, add_mul, ← Rat.cast_smul_eq_qsmul ℝ,
    mul_smul, smul_mul, mul_rowsOn]

theorem adj_rowsScale : (A.rowsScale s r).adj = A.adj.colsScale s r := by
  simp only [rowsScale, colsScale, ← Rat.cast_smul_eq_qsmul ℝ, adj_add, adj_smul, adj_rowsOn]

theorem adj_colsScale : (A.colsScale t r).adj = A.adj.rowsScale t r := by
  simp only [rowsScale, colsScale, ← Rat.cast_smul_eq_qsmul ℝ, adj_add, adj_smul, adj_colsOn]

theorem rowsScale_apply (i j) [Decidable (i ∈ s)] :
    A.rowsScale s r i j = (if i ∈ s then r else 1) • A i j := by
  classical
  by_cases h : i ∈ s <;> simp [rowsScale, rowsOn_apply, h]

theorem colsScale_apply (i j) [Decidable (j ∈ t)] :
    A.colsScale t r i j = (if j ∈ t then r else 1) • A i j := by
  classical
  by_cases h : j ∈ t <;> simp [colsScale, colsOn_apply, h]

end QMat
namespace HMat

variable {ι : Type}

def scale (u : Set ι) (r : ℚ) (A : HMat ι) : HMat ι :=
  A.onSet uᶜ + r • (A - A.onSet uᶜ - A.onSet u) + r^2 • A.onSet u

section
variable (u : Set ι) (r : ℚ) (A B : HMat ι)

theorem scale_apply (i j) [Decidable (i ∈ u)] [Decidable (j ∈ u)] :
    A.scale u r i j =
      (((if i ∈ u then r else 1) * (if j ∈ u then r else 1)) : ℚ) • A i j := by
  classical
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;>
    simp [scale, onSet_apply, hi, hj, pow_two]

theorem mat_scale :
    (A.scale u r).mat = (A.mat.colsScale u r).rowsScale u r := by
  classical
  exact QMat.ext fun _ _ => by
    rw [scale_apply, QMat.rowsScale_apply, QMat.colsScale_apply, smul_smul]

theorem scale_sq {κ : Type} (X : QMat κ ι) :
    X.sq.scale u r = (X.colsScale u r).sq := by
  apply ext
  rw [mat_scale, mat_sq, mat_sq, QMat.colsScale_mul, QMat.rowsScale_mul, QMat.adj_colsScale]

theorem quad_scale (x : QCol ι) :
    (A.scale u r).quad x = A.quad (x.rowsScale u r) := by
  rw [quad, quad, mat_scale, QMat.adj_rowsScale, QMat.mul_rowsScale, QMat.mul_rowsScale,
    QMat.colsScale_mul]

theorem scale_mono : Monotone (scale u r) := by
  intro A B h x
  rw [quad_scale, quad_scale]
  exact h _

@[simp] theorem scale_zero : (0 : HMat ι).scale u r = 0 := by simp [scale]

theorem scale_nonneg {A : HMat ι} (h : 0 ≤ A) : 0 ≤ A.scale u r :=
  (scale_zero u r).symm.le.trans (scale_mono u r h)

@[simp] theorem scale_zero_eq_onSet : A.scale u 0 = A.onSet uᶜ := by simp [scale]

@[simp] theorem scale_one : A.scale u 1 = A := by simp [scale]; abel

theorem scale_add : (A+B).scale u r = A.scale u r + B.scale u r := by
  classical
  exact ext_apply fun _ _ => by simp only [mat_add, QMat.add_apply, scale_apply, smul_add]

theorem scale_sub : (A-B).scale u r = A.scale u r - B.scale u r := by
  classical
  exact ext_apply fun _ _ => by simp only [mat_sub, QMat.sub_apply, scale_apply, smul_sub]

theorem scale_smul (z : ℚ) : (z • A).scale u r = z • A.scale u r := by
  classical
  exact ext_apply fun _ _ => by
    simp only [mat_rat_smul, QMat.rat_smul_apply, scale_apply, smul_smul, mul_comm]

theorem scale_scale (z : ℚ) : (A.scale u r).scale u z = A.scale u (z*r) := by
  classical
  refine ext_apply fun i j => ?_
  rw [scale_apply, scale_apply, scale_apply, smul_smul]
  congr 1
  split_ifs <;> ring

theorem onSet_scale (s : Set ι) : (A.scale u r).onSet s = (A.onSet s).scale u r := by
  classical
  refine ext_apply fun _ _ => ?_
  rw [onSet_apply, scale_apply, scale_apply, onSet_apply]
  split_ifs <;> simp

theorem continuous_scale_param : Continuous fun r => A.scale u r := by
  unfold scale
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  fun_prop

end

variable {s t : Finset ι} {A : HMat ι}

theorem On.scale (h : A.On s) (u : Set ι) (r : ℚ) : (A.scale u r).On s := by
  rw [← onSet_eq_self_coe, onSet_scale, (onSet_eq_self_coe ..).mpr h]

theorem On.onSet_eq (h : A.On s) : A.onSet s = A := (onSet_eq_self_coe ..).mpr h

theorem On.onSet_of_subset (h : A.On s) {u : Set ι} (hu : ↑s ⊆ u) :
    A.onSet u = A := by
  rw [← h.onSet_eq, onSet_onSet, Set.inter_eq_left.mpr hu]

theorem On.onSet_of_disjoint (h : A.On s) {u : Set ι} (hu : Disjoint (s : Set ι) u) :
    A.onSet u = 0 := by
  rw [← h.onSet_eq, onSet_onSet, Set.disjoint_iff_inter_eq_empty.mp hu, onSet_empty]

theorem On.onSet_eq_zero (h : A.On s) (ht : Disjoint s t) : A.onSet t = 0 :=
  h.onSet_of_disjoint (Finset.disjoint_coe.mpr ht)

theorem On.scale_self (h : A.On s) (r : ℚ) : A.scale s r = r^2 • A := by
  simp [HMat.scale, h.onSet_eq, h.onSet_of_disjoint disjoint_compl_right]

theorem On.scale_disjoint (h : A.On s) (ht : Disjoint s t) (r : ℚ) :
    A.scale t r = A := by
  have hst : (s : Set ι) ⊆ (t : Set ι)ᶜ :=
    Set.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_coe.mpr ht)
  simp [HMat.scale, h.onSet_of_subset hst, h.onSet_eq_zero ht]

theorem onSet_scale_disjoint (A : HMat ι) (h : Disjoint s t) (r : ℚ) :
    (A.scale t r).onSet s = A.onSet s := by
  rw [onSet_scale, (on_onSet_coe ..).scale_disjoint h]

variable [DecidableEq ι]

theorem On.onSet_compl (h : A.On (s ∪ t)) (hst : Disjoint s t) :
    A.onSet (t : Set ι)ᶜ = A.onSet s := by
  rw [← h.onSet_eq, onSet_onSet, onSet_onSet, Finset.coe_union, Set.union_inter_cancel_left,
    Set.union_inter_distrib_right, Set.inter_compl_self, Set.union_empty,
    Set.inter_eq_left.mpr (Set.subset_compl_iff_disjoint_right.mpr (Finset.disjoint_coe.mpr hst))]

theorem On.scale_eq (h : A.On (s ∪ t)) (hst : Disjoint s t) (r : ℚ) :
    A.scale t r =
      A.onSet s + r • (A - A.onSet s - A.onSet t) + r^2 • A.onSet t := by
  rw [HMat.scale, h.onSet_compl hst]

end HMat
end OAI.NumberTheory.BSD.RADCOM
