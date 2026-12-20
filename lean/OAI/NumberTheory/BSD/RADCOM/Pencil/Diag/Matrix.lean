module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Diag
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.DiagPart
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.WidthBasic

/-! Lemmas on diagonal matrices, order, and widths. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι : Type} {A B : HMat ι} {s : Finset ι}

lemma diagonal_rat_smul (i : ι) (q : ℚ) (A : HMat ι) :
    (q • A).diagonal i = q * A.diagonal i := by
  rw [← Rat.cast_smul_eq_qsmul ℝ, diagonal_smul]

lemma Diagonal.rat_smul (ha : A.Diagonal) (q : ℚ) : (q • A).Diagonal := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact ha.smul _

lemma Diagonal.diagOn (s : Finset ι) (d : ι → ℝ) : (diagOn s d).Diagonal := by
  classical
  intro i j h
  rw [diagOn_apply, ite_eq_right]
  exact fun e => h e.2

lemma Diagonal.ext_on (ha : A.Diagonal) (hb : B.Diagonal)
    (has : A.On s) (hbs : B.On s)
    (h : ∀ i ∈ s, A.diagonal i = B.diagonal i) : A = B := by
  apply ha.ext hb
  intro i
  by_cases hi : i ∈ s
  · exact h i hi
  · rw [has.diagonal_eq_zero hi, hbs.diagonal_eq_zero hi]

lemma Diagonal.eq_diagOn (ha : A.Diagonal) (has : A.On s) :
    A = HMat.diagOn s A.diagonal := by
  classical
  exact ha.ext_on (.diagOn ..) has (on_diagOn ..) fun i hi => by
    rw [diagonal_diagOn, ite_eq_left hi]

lemma Diagonal.restr (ha : A.Diagonal) (s : Finset ι) : (A.restr s).Diagonal := by
  intro i j h
  rw [restr_apply]
  exact ha (fun e => h (Subtype.ext e))

lemma Diagonal.restr_eq (ha : A.Diagonal) (s : Finset ι) :
    A.restr s = HMat.diag (fun i : s => A.diagonal i) :=
  (ha.restr s).ext (.diag _) fun i => by rw [diagonal_restr, diagonal_diag]

lemma Diagonal.posDefOn_iff (ha : A.Diagonal) :
    A.PosDefOn s ↔ ∀ i ∈ s, 0 < A.diagonal i := by
  rw [← posDef_restr_iff, ha.restr_eq, posDef_diag, Subtype.forall]

lemma Diagonal.nonneg_iff_on (ha : A.Diagonal) (has : A.On s) :
    0 ≤ A ↔ ∀ i ∈ s, 0 ≤ A.diagonal i := by
  rw [← has.restr_nonneg_iff, ha.restr_eq, diag_nonneg, Subtype.forall]

lemma Diagonal.nonneg_iff (ha : A.Diagonal) :
    0 ≤ A ↔ ∀ i, 0 ≤ A.diagonal i := by
  refine ⟨diagonal_nonneg, fun h => ?_⟩
  obtain ⟨s, hs⟩ := exists_on A
  exact (ha.nonneg_iff_on hs).mpr fun i _ => h i

lemma Diagonal.le_iff_on (ha : A.Diagonal) (hb : B.Diagonal)
    (has : A.On s) (hbs : B.On s) :
    A ≤ B ↔ ∀ i ∈ s, A.diagonal i ≤ B.diagonal i := by
  rw [← has.restr_le_restr_iff hbs, ha.restr_eq, hb.restr_eq, diag_le_diag, Subtype.forall]

lemma Diagonal.le_iff (ha : A.Diagonal) (hb : B.Diagonal) :
    A ≤ B ↔ ∀ i, A.diagonal i ≤ B.diagonal i := by
  rw [← sub_nonneg, (hb.sub ha).nonneg_iff]
  simp_rw [diagonal_sub, sub_nonneg]

lemma Diagonal.qReal (ha : A.Diagonal) : A.EntriesIn qReal := by
  intro i j
  by_cases he : i = j
  · subst j; exact mem_qReal.mpr ⟨_, coe_diagonal ..⟩
  · rw [ha he]
    exact zero_mem _

lemma Diagonal.allowed {A : HMat ℕ} (ha : A.Diagonal)
    (h : ∀ i, ∃ q : ℚ, (q : ℝ) = A.diagonal i) : A.Allowed := by
  apply ha.graded
  intro i
  obtain ⟨q, hq⟩ := h i
  rw [← hq, qcoe_ratCast]
  exact SubfieldClass.ratCast_mem _ _

lemma Diagonal.width {A : HMat ℕ} (ha : A.Diagonal)
    {s} (has : A.On s) (h : ∀ i ∈ s, ∃ q : ℚ, (q : ℝ) = A.diagonal i) : A.Width s := by
  refine ⟨ha.allowed ?_, has⟩
  intro i
  by_cases hi : i ∈ s
  · exact h i hi
  · exact ⟨0, by rw [has.diagonal_eq_zero hi, Rat.cast_zero]⟩

lemma Width.diagOn {s : Finset ℕ} {d : ℕ → ℝ} (h : ∀ i ∈ s, ∃ q : ℚ, (q : ℝ) = d i) :
    (diagOn s d).Width s := by
  apply (Diagonal.diagOn ..).width (on_diagOn ..)
  intro i hi
  rw [diagonal_diagOn, ite_eq_left hi]
  exact h i hi

lemma Width.diagOn_rat (s : Finset ℕ) (d : ℕ → ℚ) :
    (HMat.diagOn s fun i => (d i : ℝ)).Width s :=
  .diagOn fun i _ => ⟨d i, rfl⟩

end OAI.NumberTheory.BSD.RADCOM.HMat
