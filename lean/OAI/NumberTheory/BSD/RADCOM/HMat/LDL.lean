module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic

/-!
# Ordered LDL

For a nonnegative matrix A supported on s, `sum_ldl` gives its decomposition
as a sum of `dᵢ • rᵢ.sq` indexed by i ∈ s, with `dᵢ := A.ldlD s i ≥ 0` and
unit-upper-triangular rows `rᵢ := A.ldlRow s i`.

Uses explicit pivoting in order, staying inside the coefficient (skew) field.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion


namespace HMat

variable {ι : Type} {s t : Finset ι} {i j : ι} {A B : HMat ι}

section Support

theorem row_eq_zero_of_diagonal (h : 0 ≤ A) (hi : A.diagonal i = 0) :
    QMat.unitRow i * A.mat = 0 := by
  rw [← quad_unitCol, quad_eq_zero h] at hi
  simpa using congrArg QMat.adj hi

theorem apply_eq_zero_of_diagonal (h : 0 ≤ A) (hi : A.diagonal i = 0) (j) :
    A i j = 0 := by
  simpa using congrArg (fun x : QRow ι => x () j) (row_eq_zero_of_diagonal h hi)

theorem on_iff_diagonal (h : 0 ≤ A) : A.On s ↔ ∀ i ∉ s, A.diagonal i = 0 := by
  refine ⟨fun hs _ => hs.diagonal_eq_zero, fun hd => on_of_rows ?_⟩
  intro i j hij
  by_contra hi
  exact hij (apply_eq_zero_of_diagonal h (hd i hi) j)

theorem diagonal_eq_zero_of_le (ha : 0 ≤ A) (h : A ≤ B) (hi : B.diagonal i = 0) :
    A.diagonal i = 0 :=
  le_antisymm ((diagonal_mono h i).trans hi.le) (diagonal_nonneg ha i)

theorem On.of_le (hb : B.On s) (ha : 0 ≤ A) (h : A ≤ B) : A.On s :=
  (on_iff_diagonal ha).mpr fun _ hi => diagonal_eq_zero_of_le ha h (hb.diagonal_eq_zero hi)

end Support

section Peel

def pivotRow (A : HMat ι) (i : ι) : QRow ι :=
  if A.diagonal i = 0 then QMat.unitRow i
  else (A.diagonal i)⁻¹ • (QMat.unitRow i * A.mat)

/-- Peel one rank-one summand. -/
def peel (A : HMat ι) (i : ι) : HMat ι :=
  A - A.diagonal i • (A.pivotRow i).sq

@[simp] theorem pivotRow_self (A : HMat ι) (i) : A.pivotRow i () i = 1 := by
  classical
  unfold pivotRow
  split
  · simp [QMat.unitRow_apply]
  next hi =>
    rw [QMat.smul_apply, QMat.unitRow_mul_apply, ← coe_diagonal, ← Quaternion.coe_smul,
      smul_eq_mul, inv_mul_cancel₀ hi, Quaternion.coe_one]

theorem On.pivotRow (h : A.On s) (hi : i ∈ s) : (A.pivotRow i).Cols s := by
  rw [HMat.pivotRow]
  split
  · exact QMat.cols_unitRow hi
  exact (h.cols.mul _).smul _

theorem smul_pivotRow (h : 0 ≤ A) (i) :
    A.diagonal i • A.pivotRow i = QMat.unitRow i * A.mat := by
  unfold pivotRow
  split
  next hi => rw [row_eq_zero_of_diagonal h hi, hi, zero_smul]
  next hi => exact smul_inv_smul₀ hi _

@[simp] theorem diagonal_peel_self (A : HMat ι) (i) : (A.peel i).diagonal i = 0 := by
  have e : (A.pivotRow i).sq.diagonal i = 1 := by
    simp [diagonal, QMat.col_mul_row_apply]
  simp [peel, e]

theorem peel_le (h : 0 ≤ A) (i) : A.peel i ≤ A :=
  sub_le_self _ (smul_nonneg (diagonal_nonneg h i) (QMat.sq_nonneg _))

theorem peel_quad (h : 0 ≤ A) (i) (x : QCol ι) :
    (A.peel i).quad x = A.quad (x - QMat.unitCol i * (A.pivotRow i * x)) := by
  rw [peel, quad, quad]
  congr 1
  have e : A.pivotRow i * QMat.unitCol i = 1 := by
    ext1
    simp [QMat.one_apply]
    exact pivotRow_self ..
  hmat [smul_pivotRow h i, QMat.adj_unitCol i, e]

theorem peel_nonneg (h : 0 ≤ A) (i) : 0 ≤ A.peel i := by
  refine nonneg_iff.mpr fun x => ?_
  rw [peel_quad h]
  exact quad_nonneg h _

end Peel

section LDL

variable [LinearOrder ι]

def peelSet (A : HMat ι) (s : Finset ι) : HMat ι :=
  s.sort.foldl peel A

def ldlStage (A : HMat ι) (s : Finset ι) (i : ι) : HMat ι :=
  A.peelSet (s.filter (· < i))

def ldlD (A : HMat ι) (s : Finset ι) (i : ι) : ℝ :=
  (A.ldlStage s i).diagonal i

def ldlRow (A : HMat ι) (s : Finset ι) (i : ι) : QRow ι :=
  (A.ldlStage s i).pivotRow i

@[simp] theorem peelSet_empty (A : HMat ι) : A.peelSet ∅ = A := by simp [peelSet]

theorem peelSet_insert (A : HMat ι) (hi : ∀ j ∈ s, i < j) :
    A.peelSet (insert i s) = (A.peel i).peelSet s := by
  unfold peelSet
  rw [Finset.sort_insert _ (fun j hj => (hi j hj).le) (fun h => lt_irrefl i (hi i h)),
    List.foldl_cons]

theorem peelSet_induction (P : HMat ι → Prop)
    (h : ∀ ⦃B⦄ i, P B → P (B.peel i)) (ha : P A) (s : Finset ι) :
    P (A.peelSet s) := by
  induction s using Finset.induction_on_min generalizing A with
  | empty => rwa [peelSet_empty]
  | insert i s hi ih => rw [peelSet_insert _ hi]; exact ih (h i ha)

theorem peelSet_nonneg (h : 0 ≤ A) (s) : 0 ≤ A.peelSet s :=
  peelSet_induction (0 ≤ ·) (fun _ i h => peel_nonneg h i) h s

theorem peelSet_le (h : 0 ≤ A) (s) : A.peelSet s ≤ A := by
  induction s using Finset.induction_on_min generalizing A with
  | empty => rw [peelSet_empty]
  | insert i s hi ih =>
    rw [peelSet_insert _ hi]
    exact (ih (peel_nonneg h i)).trans (peel_le h i)

theorem diagonal_peelSet (h : 0 ≤ A) (hi : i ∈ s) :
    (A.peelSet s).diagonal i = 0 := by
  induction s using Finset.induction_on_min generalizing A with
  | empty => simp at hi
  | insert j s hj ih =>
    rw [peelSet_insert _ hj]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact diagonal_eq_zero_of_le (peelSet_nonneg (peel_nonneg h i) _)
        (peelSet_le (peel_nonneg h i) _) (diagonal_peel_self ..)
    · exact ih (peel_nonneg h j) hi

theorem On.peelSet (ha : A.On s) (h : 0 ≤ A) (t) :
    (A.peelSet t).On (s \ t) := by
  refine (on_iff_diagonal (peelSet_nonneg h t)).mpr fun i hi => ?_
  by_cases hit : i ∈ t
  · exact diagonal_peelSet h hit
  have his : i ∉ s := fun his => hi (Finset.mem_sdiff.mpr ⟨his, hit⟩)
  exact diagonal_eq_zero_of_le (peelSet_nonneg h t) (peelSet_le h t) (ha.diagonal_eq_zero his)

theorem On.peelSet_self (ha : A.On s) (h : 0 ≤ A) : A.peelSet s = 0 := by
  have e := ha.peelSet h s
  rw [Finset.sdiff_self] at e
  exact ext_on e (on_zero _) (by simp)

theorem On.ldlStage (ha : A.On s) (h : 0 ≤ A) (i) :
    (A.ldlStage s i).On (s.filter (i ≤ ·)) := by
  rw [show s.filter (i ≤ ·) = s \ s.filter (· < i) by ext; simp; grind]
  exact ha.peelSet h _

theorem ldlD_nonneg (h : 0 ≤ A) (s i) : 0 ≤ A.ldlD s i :=
  diagonal_nonneg (peelSet_nonneg h _) _

@[simp] theorem ldlRow_self (A : HMat ι) (s i) : A.ldlRow s i () i = 1 :=
  pivotRow_self ..

theorem cols_ldlRow_filter (h : 0 ≤ A) (ha : A.On s) (hi : i ∈ s) :
    (A.ldlRow s i).Cols (s.filter (i ≤ ·)) :=
  (ha.ldlStage h i).pivotRow (by simp [hi])

theorem cols_ldlRow (h : 0 ≤ A) (ha : A.On s) (hi : i ∈ s) :
    (A.ldlRow s i).Cols s :=
  (cols_ldlRow_filter h ha hi).mono (Finset.filter_subset ..)

theorem ldlRow_of_lt (h : 0 ≤ A) (ha : A.On s) (hi : i ∈ s) (hj : j < i) :
    A.ldlRow s i () j = 0 :=
  (cols_ldlRow_filter h ha hi).eq_zero (by simp [hj.not_ge]) _

theorem sum_ldl_partial (A : HMat ι) (s : Finset ι) :
    ∑ i ∈ s, A.ldlD s i • (A.ldlRow s i).sq = A - A.peelSet s := by
  induction s using Finset.induction_on_min generalizing A with
  | empty => simp
  | insert i s hi ih =>
    have hi' : i ∉ s := fun hi' => lt_irrefl _ (hi i hi')
    rw [Finset.sum_insert hi', peelSet_insert _ hi]
    have e : A.ldlStage (insert i s) i = A := by
      rw [ldlStage, Finset.filter_insert, ite_eq_right (lt_irrefl i),
        Finset.filter_false_of_mem (fun j hj => (hi j hj).not_gt), peelSet_empty]
    have e' : ∀ j ∈ s, A.ldlStage (insert i s) j = (A.peel i).ldlStage s j := by
      intro j hj
      rw [ldlStage, Finset.filter_insert, ite_eq_left (hi j hj), ldlStage,
        peelSet_insert _ (fun k hk => hi k (Finset.mem_filter.mp hk).1)]
    unfold ldlD ldlRow at *
    rw [e, Finset.sum_congr rfl (fun j hj => congrArg
      (fun B : HMat ι => B.diagonal j • (B.pivotRow j).sq) (e' j hj)), ih]
    rw [← add_sub_assoc, peel, add_sub_cancel]

theorem sum_ldl (h : 0 ≤ A) (ha : A.On s) :
    ∑ i ∈ s, A.ldlD s i • (A.ldlRow s i).sq = A := by
  rw [sum_ldl_partial, ha.peelSet_self h, sub_zero]

end LDL

section Entries
variable {S : Type} [SetLike S ℍ] [SubfieldClass S ℍ] {R : S}

theorem EntriesIn.pivotRow (ha : A.EntriesIn R) (i) : (A.pivotRow i).EntriesIn R := by
  rw [HMat.pivotRow]
  split
  · exact QMat.entriesIn_unitRow R i
  apply ((QMat.entriesIn_unitRow R i).mul ha.mat).smul
  rw [Quaternion.coe_inv]
  exact inv_mem (ha.diagonal i)

variable [StarMemClass S ℍ]

theorem EntriesIn.peel (ha : A.EntriesIn R) (i) : (A.peel i).EntriesIn R :=
  ha.sub ((ha.pivotRow i).sq.smul (ha.diagonal i))

variable [LinearOrder ι]

theorem EntriesIn.peelSet (ha : A.EntriesIn R) (s) : (A.peelSet s).EntriesIn R :=
  peelSet_induction (fun B => B.EntriesIn R) (fun _ i h => h.peel i) ha s

theorem EntriesIn.ldlD (ha : A.EntriesIn R) (s i) : (A.ldlD s i : ℍ) ∈ R :=
  (ha.peelSet _).diagonal _

theorem EntriesIn.ldlRow (ha : A.EntriesIn R) (s i) : (A.ldlRow s i).EntriesIn R :=
  (ha.peelSet _).pivotRow _

end Entries

end HMat

/-! ## Stacking rows -/

namespace QMat
variable {ι κ : Type} {s : Finset ι} {t : Finset κ}

/-- Stack rows. -/
def stackRows (s : Finset ι) (x : ι → QRow κ) : QMat ι κ :=
  ∑ i ∈ s, unitCol i * x i

theorem stackRows_apply [DecidableEq ι] (s : Finset ι) (x : ι → QRow κ) (i j) :
    stackRows s x i j = if i ∈ s then x i () j else 0 := by
  simp [stackRows, col_mul_row_apply, unitCol_apply]

theorem rows_stackRows (s : Finset ι) (x : ι → QRow κ) :
    (stackRows s x).Rows s := by
  classical
  intro i j hij
  by_contra hi
  exact hij (by rw [stackRows_apply, ite_eq_right hi])

theorem cols_stackRows {x : ι → QRow κ} (h : ∀ i ∈ s, (x i).Cols t) :
    (stackRows s x).Cols t := by
  classical
  intro i j hij
  rw [stackRows_apply] at hij
  split at hij
  next hi => exact h i hi hij
  exact (hij rfl).elim

theorem entriesIn_stackRows {S : Type} [SetLike S ℍ] [ZeroMemClass S ℍ] {R : S}
    {x : ι → QRow κ} (h : ∀ i ∈ s, (x i).EntriesIn R) :
    (stackRows s x).EntriesIn R := by
  classical
  intro i j
  rw [stackRows_apply]
  split
  next hi => exact h i hi _ _
  exact zero_mem R

theorem unitRow_mul_stackRows (x : ι → QRow κ) {i} (hi : i ∈ s) :
    unitRow i * stackRows s x = x i := by
  classical
  exact ext fun _ _ => by rw [unitRow_mul_apply, stackRows_apply, ite_eq_left hi]

theorem Rows.sum_sq {X : QMat ι κ} (h : X.Rows s) :
    ∑ i ∈ s, (unitRow i * X).sq = X.sq := by
  apply HMat.ext
  rw [HMat.mat_sum, HMat.mat_sq]
  conv => rhs; arg 2; rw [← h.diagId_mul]
  rw [diagId_eq_sum, sum_mul, mul_sum]
  simp [mul_assoc]

theorem sq_stackRows (s : Finset ι) (x : ι → QRow κ) :
    (stackRows s x).sq = ∑ i ∈ s, (x i).sq := by
  rw [← (rows_stackRows s x).sum_sq]
  exact Finset.sum_congr rfl fun i hi => by rw [unitRow_mul_stackRows _ hi]

end QMat

/-! ## Gram factorization -/

namespace HMat
variable {ι : Type} {s : Finset ι} {A : HMat ι}

section

variable [LinearOrder ι]

def ldlMat (A : HMat ι) (s : Finset ι) : QMat ι ι :=
  QMat.stackRows s (A.ldlRow s)

theorem on_ldlMat (h : 0 ≤ A) (ha : A.On s) : (A.ldlMat s).On s :=
  ⟨QMat.rows_stackRows .., QMat.cols_stackRows fun _ => cols_ldlRow h ha⟩

theorem ldlMat_apply (A : HMat ι) (s : Finset ι) (i j) :
    A.ldlMat s i j = if i ∈ s then A.ldlRow s i () j else 0 :=
  QMat.stackRows_apply ..

theorem EntriesIn.ldlMat {S : Type} [SetLike S ℍ] [SubfieldClass S ℍ]
    [StarMemClass S ℍ] {R : S} (ha : A.EntriesIn R) (s) :
    (A.ldlMat s).EntriesIn R :=
  QMat.entriesIn_stackRows fun i _ => ha.ldlRow s i

def chol (A : HMat ι) (s : Finset ι) : QMat ι ι :=
  QMat.stackRows s fun i => √(A.ldlD s i) • A.ldlRow s i

theorem on_chol (h : 0 ≤ A) (ha : A.On s) : (A.chol s).On s :=
  ⟨QMat.rows_stackRows .., QMat.cols_stackRows fun _ hi => (cols_ldlRow h ha hi).smul _⟩

theorem sq_chol (h : 0 ≤ A) (ha : A.On s) : (A.chol s).sq = A := by
  rw [chol, QMat.sq_stackRows]
  refine Eq.trans ?_ (sum_ldl h ha)
  exact Finset.sum_congr rfl fun i _ => by rw [QMat.sq_smul, Real.sq_sqrt (ldlD_nonneg h _ _)]

end

theorem On.exists_sq (ha : A.On s) (h : 0 ≤ A) :
    ∃ X : QMat ι ι, X.On s ∧ X.sq = A := by
  let : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact ⟨_, on_chol h ha, sq_chol h ha⟩

theorem exists_sq (h : 0 ≤ A) : ∃ X : QMat ι ι, X.sq = A := by
  obtain ⟨_, ha⟩ := A.exists_on
  obtain ⟨X, _, e⟩ := ha.exists_sq h
  exact ⟨X, e⟩

theorem On.exists_sum_cov (ha : A.On s) (h : 0 ≤ A) :
    ∃ x : ι → QCol ι, (∀ i, (x i).Rows s) ∧ ∑ i ∈ s, (x i).cov = A := by
  obtain ⟨X, hx, e⟩ := ha.exists_sq h
  exact ⟨fun i => (QMat.unitRow i * X).adj, fun i => (hx.2.mul _).adj,
    by simp_rw [QMat.cov_adj]; exact hx.1.sum_sq.trans e⟩

theorem exists_sum_cov (h : 0 ≤ A) :
    ∃ (s : Finset ι) (x : ι → QCol ι), ∑ i ∈ s, (x i).cov = A := by
  obtain ⟨_, ha⟩ := A.exists_on
  obtain ⟨x, _, e⟩ := ha.exists_sum_cov h
  exact ⟨_, x, e⟩

theorem exists_sum_cov_fintype [Fintype ι] (h : 0 ≤ A) :
    ∃ x : ι → QCol ι, ∑ i, (x i).cov = A := by
  obtain ⟨x, _, e⟩ := (on_univ A).exists_sum_cov h
  exact ⟨x, e⟩

theorem nonneg_cov_induction (P : HMat ι → Prop)
    (zero : P 0) (add : ∀ ⦃B⦄, 0 ≤ B → P B → ∀ x : QCol ι, P (B + x.cov))
    (h : 0 ≤ A) : P A := by
  classical
  obtain ⟨s, x, rfl⟩ := exists_sum_cov h
  clear h
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm]
    exact add (Finset.sum_nonneg fun i _ => (x i).cov_nonneg) ih _

end HMat
end OAI.NumberTheory.BSD.RADCOM
