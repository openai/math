module
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Successive Schur reductions

`reduce` eliminates the left indices of D. Under positive definiteness of
the pivot (principal block on the indices eliminated),
`reduce` is characterized by its lower bounds. It is transitive
under reassociation of sums.
Also, functoriality for triangular congruences.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion


namespace HMat

variable {I J K L : Type}

section

variable [Finite I]

/-- Eliminate the left indices by Schur complement. -/
def reduce (D : HMat (I ⊕ J)) : HMat J :=
  D.ul.schur D.ur D.lr

theorem reduce_block (A : HMat I) (B : QMat I J) (C : HMat J) :
    (A.block B C).reduce = A.schur B C := rfl

variable {D : HMat (I ⊕ J)}

theorem posDef_iff_reduce :
    D.PosDef ↔ D.ul.PosDef ∧ D.reduce.PosDef :=
  (iff_of_eq (congrArg PosDef (block_parts D).symm)).trans posDef_block_iff

theorem PosDef.reduce (h : D.PosDef) : D.reduce.PosDef :=
  (posDef_iff_reduce.mp h).2

theorem detP_reduce [Finite J] (D : HMat (I ⊕ J)) :
    D.detP = D.ul.detP * D.reduce.detP :=
  (congrArg detP (block_parts D).symm).trans (detP_block ..)

theorem le_reduce_iff (h : D.ul.PosDef) (A : HMat J) :
    A ≤ D.reduce ↔ block 0 0 A ≤ D := by
  rw [reduce, le_schur_iff h, block_parts]

theorem reduce_mono (h : D.ul.PosDef) {D' : HMat (I ⊕ J)} (he : D ≤ D') :
    D.reduce ≤ D'.reduce :=
  schur_mono h (by rw [block_parts, block_parts]; exact he)

theorem reduce_le_lr (h : D.ul.PosDef) : D.reduce ≤ D.lr :=
  schur_le h

theorem reduce_add_right (D : HMat (I ⊕ J)) (A : HMat J) :
    (D + block 0 0 A).reduce = D.reduce + A := by
  rw [← block_parts D, add_block, reduce_block, reduce_block, add_zero, add_zero,
    schur, schur, add_sub_right_comm]

theorem reduce_of_isEmpty [IsEmpty I] (D : HMat (I ⊕ J)) : D.reduce = D.lr := by
  rw [reduce, Subsingleton.elim D.ur 0, schur_zero]

end

/-! ## Reassociation -/

section Assoc

variable [Finite I] [Finite J] [Finite K]
variable {D : HMat (I ⊕ (J ⊕ K))}

theorem select_equiv_le_iff {A : HMat I} {B : HMat J} (e : J ≃ I) :
    A.select e ≤ B ↔ A ≤ B.select e.symm := by
  constructor
  · intro h
    have h' := select_mono e.symm h
    beta_reduce at h'
    rwa [select_select, Equiv.self_comp_symm, select_id] at h'
  · intro h
    have h' := select_mono e h
    beta_reduce at h'
    rwa [select_select, Equiv.symm_comp_self, select_id] at h'

theorem select_sumAssoc_block (A : HMat I) (B : QMat I (J ⊕ K)) (C : HMat (J ⊕ K)) :
    (A.block B C).select (Equiv.sumAssoc ..) =
      (A.block B.left C.ul).block (B.right.vcat C.ur) C.lr := by
  ext ((_ | _) | _) ((_ | _) | _) : 2 <;> simp [star_apply]

theorem ul_select_sumAssoc (D : HMat (I ⊕ (J ⊕ K))) :
    (D.select (Equiv.sumAssoc ..)).ul = D.ul.block D.ur.left D.lr.ul := by
  conv => lhs; rw [← block_parts D]
  rw [select_sumAssoc_block, ul_block]

theorem reduce_ul_select_sumAssoc (D : HMat (I ⊕ (J ⊕ K))) :
    (D.select (Equiv.sumAssoc ..)).ul.reduce = D.reduce.ul := by
  rw [ul_select_sumAssoc, reduce_block, reduce]
  unfold schur
  hmat

theorem detP_ul_select_sumAssoc (D : HMat (I ⊕ (J ⊕ K))) :
    (D.select (Equiv.sumAssoc ..)).ul.detP = D.ul.detP * D.reduce.ul.detP := by
  rw [detP_reduce, reduce_ul_select_sumAssoc, ul_select_sumAssoc, ul_block]

theorem posDef_ul_select_sumAssoc :
    (D.select (Equiv.sumAssoc ..)).ul.PosDef ↔ D.ul.PosDef ∧ D.reduce.ul.PosDef := by
  rw [posDef_iff_reduce, reduce_ul_select_sumAssoc, ul_select_sumAssoc, ul_block]

theorem reduce_select_sumAssoc (h : (D.select (Equiv.sumAssoc ..)).ul.PosDef) :
    (D.select (Equiv.sumAssoc ..)).reduce = D.reduce.reduce := by
  obtain ⟨h₁, h₂⟩ := posDef_ul_select_sumAssoc.mp h
  apply eq_of_forall_le_iff
  intro X
  rw [le_reduce_iff h, le_reduce_iff h₂, le_reduce_iff h₁]
  have e : (block 0 0 (block 0 0 X)).select (Equiv.sumAssoc I J K) = block 0 0 X := by
    rw [select_sumAssoc_block]; hmat
  rw [← e, select_equiv_le_iff, select_select, Equiv.self_comp_symm, select_id]

end Assoc

/-! ## Congruence -/

section Congruence

variable [Finite I] [Finite K] {A : HMat I} {X : QMat I K} {Z : QMat K I}

private theorem mul_inv_pull (h : IsUnit A.mat)
    (hx : X * Z = 1) (hz : Z * X = 1) :
    (A.pull X).mat * (A⁻¹.push Z).mat = 1 := by
  hmat [hx, hz, show A.mat * A⁻¹.mat = 1 from QMat.mul_inv h]

theorem isUnit_pull (hx : X * Z = 1) (hz : Z * X = 1) :
    IsUnit (A.pull X).mat ↔ IsUnit A.mat := by
  constructor
  · intro h
    have e := QMat.isUnit_of_mul_eq_one (mul_inv_pull h hz hx)
    rwa [← pull_mul, hx, pull_one] at e
  exact fun h => QMat.isUnit_of_mul_eq_one (mul_inv_pull h hx hz)

theorem inv_pull (A : HMat I) (hx : X * Z = 1) (hz : Z * X = 1) :
    (A.pull X)⁻¹ = A⁻¹.push Z := by
  apply ext
  rw [mat_inv]
  by_cases h : IsUnit A.mat
  · exact QMat.inv_eq_of_mul_eq_one (mul_inv_pull h hx hz)
  rw [QMat.inv_eq_zero_of_not_isUnit (mt (isUnit_pull hx hz).mp h),
    mat_push, mat_inv, QMat.inv_eq_zero_of_not_isUnit h, QMat.mul_zero, QMat.zero_mul]

theorem inv_select (A : HMat I) (e : K ≃ I) :
    (A.select e)⁻¹ = A⁻¹.select e := by
  rw [select, ← pull_adj]
  exact inv_pull _ (QMat.adj_select_mul_select e.bijective) (QMat.select_mul_adj e.injective)

omit [Finite I] [Finite K] in
theorem ul_pull_block_upper (D : HMat (I ⊕ J)) (X : QMat I K) (W : QMat I L) (Y : QMat J L) :
    (D.pull (.block X W 0 Y)).ul = D.ul.pull X := by hmat

theorem reduce_pull_block_diag (D : HMat (I ⊕ J))
    (hx : X * Z = 1) (hz : Z * X = 1) (Y : QMat J L) :
    (D.pull (.block X 0 0 Y)).reduce = D.reduce.pull Y := by
  unfold reduce schur
  rw [ul_pull_block_upper, inv_pull _ hx hz]
  hmat [hx]

theorem reduce_pull_block_upper {D : HMat (I ⊕ J)} (h : IsUnit D.ul.mat)
    (hx : X * Z = 1) (hz : Z * X = 1) (W : QMat I L) (Y : QMat J L) :
    (D.pull (.block X W 0 Y)).reduce = D.reduce.pull Y := by
  unfold reduce schur
  rw [ul_pull_block_upper, inv_pull _ hx hz]
  hmat [hx, show D.ul.mat * D.ul⁻¹.mat = 1 from QMat.mul_inv h]

omit [Finite I] in
theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.select_sum_map [Finite L] (f : K → I) (g : L → J) :
    QMat.select (Sum.map f g) = QMat.block (QMat.select f) 0 0 (QMat.select g) := by
  classical
  ext (_ | _) (_ | _) : 1 <;> simp [QMat.select_apply]

theorem reduce_select [Finite L] (D : HMat (I ⊕ J)) (f : K ≃ I) (g : L → J) :
    (D.select (Sum.map f g)).reduce = D.reduce.select g := by
  rw [select, select, QMat.select_sum_map, ← pull_adj, QMat.adj_block, QMat.adj_zero,
    QMat.adj_zero, reduce_pull_block_diag _ (QMat.adj_select_mul_select f.bijective)
    (QMat.select_mul_adj f.injective), pull_adj]

omit [Finite I] in
theorem ul_select_sum_map [Finite L] (D : HMat (I ⊕ J)) (f : K → I) (g : L → J) :
    (D.select (Sum.map f g)).ul = D.ul.select f := by ext : 2; simp

omit [Finite I] in
theorem lr_select_sum_map [Finite L] (D : HMat (I ⊕ J)) (f : K → I) (g : L → J) :
    (D.select (Sum.map f g)).lr = D.lr.select g := by ext : 2; simp

omit [Finite I] in
theorem select_sum_map_block [Finite L] (A : HMat I) (B : QMat I J) (C : HMat J)
    (f : K → I) (g : L → J) :
    (A.block B C).select (Sum.map f g) =
      (A.select f).block (QMat.select f * B * (QMat.select g).adj) (C.select g) := by
  rw [select, QMat.select_sum_map]
  hmat

end Congruence

end HMat
end OAI.NumberTheory.BSD.RADCOM
