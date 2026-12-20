module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.QMat.Coords

/-! Diagonal part and diagonality for Hermitian matrices on arbitrary axes. -/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.HMat

variable {ι κ : Type} {A B : HMat ι}

def Diagonal (A : HMat ι) : Prop := ∀ ⦃i j⦄, i ≠ j → A i j = 0

open scoped Classical in
def diagPart (A : HMat ι) : HMat ι where
  mat := QMat.of (fun i j => if i = j then A i j else 0) (by
    obtain ⟨s,t,h⟩ := A.mat.isFinite
    refine ⟨s,t,?_⟩
    intro i j
    split
    · exact fun hz => h hz
    · simp)
  adj_mat := by
    apply QMat.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [star_apply]
    · simp [h, Ne.symm h]

lemma diagPart_apply [DecidableEq ι] (A : HMat ι) (i j) :
    A.diagPart i j = if i = j then A i j else 0 := by
  unfold diagPart
  rw [QMat.of_apply]
  split <;> rfl

@[simp] lemma diagPart_apply_self (A : HMat ι) (i) :
    A.diagPart i i = A i i := by
  classical
  simp [diagPart_apply]

@[simp] lemma diagonal_diagPart (A : HMat ι) :
    A.diagPart.diagonal = A.diagonal := by
  funext i; simp [diagonal]

lemma diagPart_diagonal (A : HMat ι) : A.diagPart.Diagonal := by
  classical
  intro i j h
  simp [diagPart_apply,h]

lemma Diagonal.ext (ha : A.Diagonal) (hb : B.Diagonal)
    (he : ∀ i, A.diagonal i = B.diagonal i) : A = B := by
  apply ext_apply
  intro i j
  by_cases h : i = j
  · subst j
    rw [← coe_diagonal, ← coe_diagonal, he]
  · rw [ha h, hb h]

lemma Diagonal.diagPart (h : A.Diagonal) : A.diagPart = A :=
  (diagPart_diagonal A).ext h (by simp)

@[simp] lemma diagPart_eq_self : A.diagPart = A ↔ A.Diagonal :=
  ⟨fun h => h ▸ diagPart_diagonal A, Diagonal.diagPart⟩

lemma diagPart_eq_diag [Finite ι] (A : HMat ι) :
    A.diagPart = diag A.diagonal := by
  classical
  apply ext_apply
  intro i j
  by_cases h : i = j
  · subst j; simp [QMat.diag_apply]
  · simp [diagPart_apply, QMat.diag_apply, h]

lemma Diagonal.eq_diag [Finite ι] (h : A.Diagonal) :
    A = diag A.diagonal :=
  h.diagPart.symm.trans (diagPart_eq_diag A)

lemma Diagonal.diag [Finite ι] (d : ι → ℝ) : (diag d).Diagonal := by
  classical
  intro i j h
  simp [QMat.diag_apply,h]

lemma Diagonal.diagId (s : Finset ι) : (diagId s).Diagonal := by
  classical
  intro i j h
  simp [QMat.diagId_apply,h]

lemma Diagonal.zero : (0 : HMat ι).Diagonal := fun _ _ _ => rfl

lemma Diagonal.add (ha : A.Diagonal) (hb : B.Diagonal) : (A+B).Diagonal := by
  intro i j h
  simp [ha h,hb h]

lemma Diagonal.smul (h : A.Diagonal) (r : ℝ) : (r • A).Diagonal := by
  intro i j hne
  simp [h hne]

lemma Diagonal.neg (h : A.Diagonal) : (-A).Diagonal := by
  intro i j hne
  simp [h hne]

lemma Diagonal.sub (ha : A.Diagonal) (hb : B.Diagonal) : (A-B).Diagonal := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma Diagonal.sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Diagonal) : (∑ i ∈ s, f i).Diagonal := by
  intro i j hij
  rw [mat_sum, QMat.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij

lemma diagPart_nz {i j} (h : A.diagPart i j ≠ 0) : i = j ∧ A i j ≠ 0 := by
  classical
  rw [diagPart_apply] at h
  split at h
  · exact ⟨‹_›,h⟩
  · exact (h rfl).elim

lemma On.diagPart {s} (h : A.On s) : A.diagPart.On s :=
  ⟨fun _ _ hz => h.1 (diagPart_nz hz).2, fun _ _ hz => h.2 (diagPart_nz hz).2⟩

lemma Diagonal.graded {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    (h : A.Diagonal) {K : C → S} {c : ι → C}
    (hmem : ∀ i, (A.diagonal i : ℍ) ∈ K (c i)) :
    A.Graded K c := by
  constructor
  · intro i j hz
    by_cases e : i = j
    · rw [e]
    · exact (hz (h e)).elim
  · intro i j
    by_cases e : i = j
    · subst j; rw [← coe_diagonal]; exact hmem i
    · rw [h e]; exact zero_mem _

lemma Graded.diagPart {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    {K : C → S} {c : ι → C} (h : A.Graded K c) : A.diagPart.Graded K c :=
  (diagPart_diagonal A).graded fun i => by
    rw [diagonal_diagPart,coe_diagonal]
    exact h.mem i i

lemma diagPart_eq_sum {s} (h : A.On s) :
    A.diagPart = ∑ i ∈ s, A.diagonal i • diagId {i} := by
  classical
  apply (diagPart_diagonal A).ext
  · exact .sum fun i _ => (.smul (.diagId _) _)
  · intro i
    rw [diagonal_diagPart]
    simp only [diagonal, mat_sum, QMat.sum_apply, mat_smul, mat_diagId,
      QMat.smul_apply, QMat.diagId_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hi; simp [h.1.eq_zero hi]

lemma Diagonal.eq_sum {s} (h : A.Diagonal) (hs : A.On s) :
    A = ∑ i ∈ s, A.diagonal i • HMat.diagId {i} :=
  h.diagPart.symm.trans (diagPart_eq_sum hs)

lemma Diagonal.mul_apply (h : A.Diagonal) (M : QMat ι κ) (i j) :
    (A.mat * M) i j = A i i * M i j := by
  rw [QMat.mul_apply, finsum_eq_single _ i]
  intro k hk
  rw [h (Ne.symm hk), zero_mul]

lemma Diagonal.pull (h : A.Diagonal) (P : QMat ι κ)
    (hp : ∀ ⦃i j k⦄, P i j ≠ 0 → P i k ≠ 0 → j = k) :
    (A.pull P).Diagonal := by
  intro j k hjk
  rw [mat_pull, QMat.mul_assoc, QMat.mul_apply]
  have hzero (i : ι) : P.adj j i * (A.mat * P) i k = 0 := by
    rw [QMat.adj_apply, h.mul_apply]
    by_cases hz : P i j = 0
    · simp [hz]
    · have : P i k = 0 := not_ne_iff.mp (fun hn => hjk (hp hz hn))
      simp [this]
  simp only [hzero, finsum_zero]

end OAI.NumberTheory.BSD.RADCOM.HMat
