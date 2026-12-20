module
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
public import OAI.NumberTheory.BSD.RADCOM.HMat.LDL
public import OAI.NumberTheory.BSD.RADCOM.HMat.DetBlock

/-!
# Determinant via LDL. Monotonicity and Cauchy-Schwarz style bounds.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion


namespace HMat

variable {ι κ : Type} {A B : HMat ι} {s : Finset ι}

theorem diag_pull [Fintype ι] (d : ι → ℝ) (X : QMat ι κ) :
    (diag d).pull X = ∑ i, d i • (QMat.unitRow i * X).sq := by
  rw [diag_eq_sum, sum_pull]
  simp only [smul_pull, ← QMat.sq_adj, QMat.adj_unitCol, QMat.sq_mul]

theorem diagOn_pull (s : Finset ι) (d : ι → ℝ) (X : QMat ι κ) :
    (diagOn s d).pull X = ∑ i ∈ s, d i • (QMat.unitRow i * X).sq := by
  rw [diagOn, ← pull_mul, diag_pull, ← Finset.sum_attach s]
  rw [Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show QMat.unitRow i * (QMat.pick s * X) = QMat.unitRow i.val * X by ext1; simp]

section LDL

variable [LinearOrder ι]

theorem pull_ldlMat (h : 0 ≤ A) (ha : A.On s) :
    (diagOn s (A.ldlD s)).pull (A.ldlMat s) = A := by
  rw [diagOn_pull]
  refine Eq.trans ?_ (sum_ldl h ha)
  exact Finset.sum_congr rfl fun i hi => by rw [ldlMat, QMat.unitRow_mul_stackRows _ hi]

theorem gdet_ldlMat_restr (h : 0 ≤ A) (ha : A.On s) :
    (QMat.pick s * A.ldlMat s * (QMat.pick s).adj).gdet = 1 := by
  rw [QMat.gdet_triangular Subtype.val]
  · simp [ldlMat_apply]
  · intro i j hij hj
    simp [ldlMat_apply, ldlRow_of_lt h ha i.property
      (hj.lt_of_ne (Ne.symm (fun e => hij (Subtype.ext e))))]

theorem det_restr_ldl (h : 0 ≤ A) (ha : A.On s) :
    (A.restr s).det = ∏ i ∈ s, A.ldlD s i := by
  have e := pull_ldlMat h ha
  rw [diagOn, ← pull_mul] at e
  conv => lhs; rw [← e]
  rw [restr_eq, ← pull_adj, ← pull_mul, det_pull_square, gdet_ldlMat_restr h ha,
    one_pow, mul_one, det_diag]
  simp_rw [abs_of_nonneg (ldlD_nonneg h s _)]
  exact Finset.prod_attach _ _

theorem posDefOn_iff_ldl (h : 0 ≤ A) (ha : A.On s) :
    A.PosDefOn s ↔ ∀ i ∈ s, 0 < A.ldlD s i := by
  rw [← posDef_restr_iff, posDef_iff_nonneg_and_det_pos,
    and_iff_right (restr_nonneg h _), det_restr_ldl h ha]
  constructor
  · intro hp i hi
    exact (ldlD_nonneg h s i).lt_of_ne' (Finset.prod_ne_zero_iff.mp hp.ne' i hi)
  exact Finset.prod_pos

variable [Fintype ι]

theorem pull_ldlMat_univ (h : 0 ≤ A) :
    (diag (A.ldlD Finset.univ)).pull (A.ldlMat Finset.univ) = A := by
  rw [diag_pull]
  refine Eq.trans ?_ (sum_ldl h (on_univ A))
  exact Finset.sum_congr rfl fun i hi => by rw [ldlMat, QMat.unitRow_mul_stackRows _ hi]

theorem gdet_ldlMat (h : 0 ≤ A) : (A.ldlMat Finset.univ).gdet = 1 := by
  rw [QMat.gdet_triangular id]
  · simp [ldlMat_apply]
  · intro i j hij hj
    rw [ldlMat_apply, ite_eq_left (Finset.mem_univ i)]
    exact ldlRow_of_lt h (on_univ A) (Finset.mem_univ i) (lt_of_le_of_ne hj (Ne.symm hij))

theorem det_ldl (h : 0 ≤ A) : A.det = ∏ i, A.ldlD Finset.univ i := by
  conv => lhs; rw [← pull_ldlMat_univ h]
  rw [det_pull_square, gdet_ldlMat h, one_pow, mul_one, det_diag]
  simp_rw [abs_of_nonneg (ldlD_nonneg h _ _)]

theorem posDef_iff_ldl (h : 0 ≤ A) : A.PosDef ↔ ∀ i, 0 < A.ldlD Finset.univ i := by
  simpa using posDefOn_iff_ldl h (on_univ A)

end LDL

theorem EntriesIn.exists_eq_pull_diag {S : Type} [SetLike S ℍ] [SubfieldClass S ℍ]
    [StarMemClass S ℍ] {R : S} [Finite ι]
    (ha : A.EntriesIn R) (h : 0 ≤ A) :
    ∃ (d : ι → ℝ) (X : QMat ι ι), (∀ i, (d i : ℍ) ∈ R) ∧ (∀ i, 0 ≤ d i) ∧
      (A.PosDef ↔ ∀ i, 0 < d i) ∧ X.EntriesIn R ∧ X.gdet = 1 ∧ A = (diag d).pull X := by
  let := Fintype.ofFinite ι
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨_, _, ha.ldlD _, ldlD_nonneg h _, posDef_iff_ldl h, ha.ldlMat _,
    gdet_ldlMat h, (pull_ldlMat_univ h).symm⟩

theorem detP_add_cov [Finite ι] (ha : A.PosDef) (x : QCol ι) :
    (A + x.cov).detP = A.detP * (1 + A⁻¹.quad x) := by
  have := detP_update ha x 1
  rw [one_smul, one_mul, max_eq_left (add_nonneg zero_le_one
    (quad_nonneg ha.inv.nonneg _))] at this
  exact this

theorem detP_mono [Finite ι] : Monotone (detP (ι := ι)) := by
  intro A B h
  by_cases ha : A.PosDef
  · rw [show B = A + (B-A) by abel]
    refine nonneg_cov_induction (fun X => A.detP ≤ (A + X).detP) (by simp)
      (fun X hx ih x => ih.trans ?_) (sub_nonneg.mpr h)
    have hp := ha.of_le (le_add_of_nonneg_right hx)
    rw [← add_assoc, detP_add_cov hp]
    exact le_mul_of_one_le_right (detP_nonneg _)
      (le_add_of_nonneg_right (quad_nonneg hp.inv.nonneg _))
  rw [detP_of_not_posDef ha]
  exact detP_nonneg _

theorem det_mono [Finite ι] (ha : 0 ≤ A) (h : A ≤ B) : A.det ≤ B.det := by
  rw [← detP_of_nonneg ha, ← detP_of_nonneg (ha.trans h)]
  exact detP_mono h

theorem PosDef.detP_lt [Finite ι] (ha : A.PosDef) (h : A < B) :
    A.detP < B.detP := by
  obtain ⟨s, x, e⟩ := exists_sum_cov (sub_nonneg.mpr h.le)
  obtain ⟨i, hi, hxi⟩ : ∃ i ∈ s, x i ≠ 0 := by
    by_contra! hx
    exact h.ne (sub_eq_zero.mp (e.symm.trans (Finset.sum_eq_zero
      (fun i hi => by simp [hx i hi])))).symm
  have he : A + (x i).cov ≤ B := by
    rw [add_comm, ← le_sub_iff_add_le, ← e]
    exact Finset.single_le_sum (fun j _ => (x j).cov_nonneg) hi
  refine lt_of_lt_of_le ?_ (detP_mono he)
  rw [detP_add_cov ha]
  exact lt_mul_of_one_lt_right (detP_pos.mpr ha) (lt_add_of_pos_right _ (ha.inv hxi))

theorem detP_le_norm [Finite ι] (A : HMat ι) : A.detP ≤ ‖A‖ ^ Nat.card ι := by
  simpa [detP_smul (norm_nonneg A)] using detP_mono (le_norm_smul_one A)

theorem det_le_prod_diagonal [Fintype ι] (ha : 0 ≤ A) :
    A.det ≤ ∏ i, A.diagonal i := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  rw [det_ldl ha]
  exact Finset.prod_le_prod₀ (fun i _ => ldlD_nonneg ha _ i)
    (fun i _ => diagonal_mono (peelSet_le ha _) i)

theorem detP_le_prod_diagonal [Fintype ι] (A : HMat ι) :
    A.detP ≤ ∏ i, max (A.diagonal i) 0 := by
  by_cases ha : A.PosDef
  · simp only [max_eq_left (diagonal_nonneg ha.nonneg _), ha.detP_eq]
    exact det_le_prod_diagonal ha.nonneg
  rw [detP_of_not_posDef ha]
  exact Finset.prod_nonneg fun _ _ => le_max_right _ _

theorem detP_block_le [Finite ι] [Finite κ] (A : HMat ι) (X : QMat ι κ) (C : HMat κ) :
    (A.block X C).detP ≤ A.detP * C.detP := by
  rw [detP_block]
  by_cases ha : A.PosDef
  · exact mul_le_mul_of_nonneg_left (detP_mono (sub_le_self _ (pull_nonneg ha.inv.nonneg _)))
      (detP_nonneg _)
  rw [detP_of_not_posDef ha, zero_mul, zero_mul]

end HMat

namespace QMat

variable {ι κ γ : Type}

theorem vol_hcat_le [Finite κ] [Finite γ] (X : QMat ι κ) (Y : QMat ι γ) :
    (X.hcat Y).vol ≤ X.vol * Y.vol := by
  simp only [← detP_sq]
  rw [show (X.hcat Y).sq = X.sq.block (X.adj * Y) Y.sq by hmat]
  exact HMat.detP_block_le ..

theorem vol_le_prod [Fintype κ] (X : QMat ι κ) :
    X.vol ≤ ∏ i : κ, ‖X * unitCol i‖ ^ 2 := by
  simpa only [vol, ← HMat.quad_unitCol, sq_quad] using HMat.det_le_prod_diagonal X.sq_nonneg

theorem gdet_le_prod [Fintype ι] (X : QMat ι ι) : X.gdet ≤ ∏ i : ι, ‖X * unitCol i‖ := by
  rw [← sq_le_sq₀ (gdet_nonneg _) (by positivity), ← vol_eq, ← Finset.prod_pow]
  exact vol_le_prod X

end QMat
end OAI.NumberTheory.BSD.RADCOM
