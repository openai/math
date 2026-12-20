module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic
public import OAI.NumberTheory.BSD.RADCOM.QMat.Entries

/-!
# Supports, restrictions and entry conditions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

open Filter

variable {ι κ : Type}

namespace HMat

section Entries

variable {S : Type} [SetLike S ℍ] {R : S} {A B : HMat ι}

theorem EntriesIn.mat (h : A.EntriesIn R) : A.mat.EntriesIn R := h

theorem EntriesIn.mono {T : Type} [SetLike T ℍ] {R' : T}
    (h : A.EntriesIn R) (hs : (R : Set ℍ) ⊆ R') : A.EntriesIn R' :=
  fun i j => hs (h i j)

@[simp] theorem entriesIn_scalar {x : ℝ} :
    (scalar x).EntriesIn R ↔ (x : ℍ) ∈ R :=
  QMat.entriesIn_scalar

theorem EntriesIn.diagonal (h : A.EntriesIn R) (i) : (A.diagonal i : ℍ) ∈ R := by
  rw [coe_diagonal]; exact h _ _

theorem EntriesIn.select (h : A.EntriesIn R) [Finite κ] (f : κ → ι) :
    (A.select f).EntriesIn R :=
  fun i j => by rw [select_apply]; exact h _ _

theorem EntriesIn.restr (h : A.EntriesIn R) (s : Finset ι) :
    (A.restr s).EntriesIn R := h.select _

section Subring
variable [SubringClass S ℍ]

@[simp] theorem entriesIn_zero (R : S) : (0 : HMat ι).EntriesIn R :=
  QMat.entriesIn_zero _

@[simp] theorem entriesIn_one [Finite ι] (R : S) : (1 : HMat ι).EntriesIn R :=
  QMat.entriesIn_one _

@[simp] theorem entriesIn_diagId (R : S) (s : Finset ι) : (diagId s).EntriesIn R :=
  QMat.entriesIn_diagId _ _

theorem EntriesIn.add (ha : A.EntriesIn R) (hb : B.EntriesIn R) :
    (A+B).EntriesIn R := ha.mat.add hb.mat

theorem EntriesIn.sub (ha : A.EntriesIn R) (hb : B.EntriesIn R) :
    (A-B).EntriesIn R := ha.mat.sub hb.mat

theorem EntriesIn.neg (ha : A.EntriesIn R) : (-A).EntriesIn R := ha.mat.neg

theorem EntriesIn.smul (ha : A.EntriesIn R) {t : ℝ} (ht : (t : ℍ) ∈ R) :
    (t • A).EntriesIn R := ha.mat.smul ht

theorem entriesIn_sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).EntriesIn R) : (∑ i ∈ s, f i).EntriesIn R := by
  rw [EntriesIn, mat_sum]
  exact QMat.entriesIn_sum fun i hi => (h i hi).mat

variable [StarMemClass S ℍ]

theorem EntriesIn.pull (ha : A.EntriesIn R) {M : QMat ι κ} (hm : M.EntriesIn R) :
    (A.pull M).EntriesIn R := (hm.adj.mul ha.mat).mul hm

theorem EntriesIn.push (ha : A.EntriesIn R) {M : QMat κ ι} (hm : M.EntriesIn R) :
    (A.push M).EntriesIn R := (hm.mul ha.mat).mul hm.adj

theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.EntriesIn.sq {M : QMat ι κ} (hm : M.EntriesIn R) :
    M.sq.EntriesIn R := hm.adj.mul hm

theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.EntriesIn.cov {M : QMat ι κ} (hm : M.EntriesIn R) :
    M.cov.EntriesIn R := hm.mul hm.adj

end Subring

theorem EntriesIn.rat_smul [SubfieldClass S ℍ] (ha : A.EntriesIn R) (t : ℚ) :
    (t • A).EntriesIn R := ha.mat.rat_smul t

end Entries

variable {A B : HMat ι} {s t : Finset ι}

section Support

theorem On.mat (h : A.On s) : A.mat.On s := h
theorem On.rows (h : A.On s) : A.mat.Rows s := h.1
theorem On.cols (h : A.On s) : A.mat.Cols s := h.2

theorem on_of_rows (h : A.mat.Rows s) : A.On s :=
  ⟨h, by simpa only [adj_mat] using h.adj⟩

theorem on_of_cols (h : A.mat.Cols s) : A.On s :=
  ⟨by simpa only [adj_mat] using h.adj, h⟩

theorem exists_on (A : HMat ι) : ∃ s, A.On s := A.mat.exists_on

theorem eventually_on (A : HMat ι) : ∀ᶠ s in atTop, A.On s := A.mat.eventually_on

theorem On.mono (h : A.On s) (hs : s ⊆ t) : A.On t := h.mat.mono hs

@[simp] theorem on_zero (s : Finset ι) : (0 : HMat ι).On s := QMat.on_zero _

@[simp] theorem on_univ [Fintype ι] (A : HMat ι) : A.On Finset.univ := QMat.on_univ _

theorem On.add (ha : A.On s) (hb : B.On s) : (A+B).On s := ha.mat.add hb.mat

theorem On.sub (ha : A.On s) (hb : B.On s) : (A-B).On s := ha.mat.sub hb.mat

@[simp] theorem on_neg : (-A).On s ↔ A.On s := QMat.on_neg

theorem On.neg (ha : A.On s) : (-A).On s := on_neg.mpr ha

theorem On.smul (ha : A.On s) (t : ℝ) : (t • A).On s := ha.mat.smul t

theorem On.rat_smul (ha : A.On s) (t : ℚ) : (t • A).On s := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]; exact ha.smul _

theorem on_sum {α : Type*} {u : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ u, (f i).On s) : (∑ i ∈ u, f i).On s :=
  (supported s).sum_mem h

theorem on_pull (A : HMat κ) {M : QMat κ ι} (h : M.Cols s) : (A.pull M).On s :=
  on_of_cols (h.mul _)

theorem on_push (A : HMat κ) {M : QMat ι κ} (h : M.Rows s) : (A.push M).On s :=
  on_of_cols (h.adj.mul _)

theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.Cols.sq {M : QMat κ ι} (h : M.Cols s) : M.sq.On s :=
  on_of_cols (h.mul _)

theorem _root_.OAI.NumberTheory.BSD.RADCOM.QMat.Rows.cov {M : QMat ι κ} (h : M.Rows s) : M.cov.On s :=
  on_of_rows (h.mul _)

@[simp] theorem on_diagId (s : Finset ι) : (diagId s).On s := QMat.on_diagId _

theorem On.tr (h : A.On s) : A.tr = ∑ i ∈ s, A.diagonal i :=
  QMat.tr_of_rows h.rows

theorem On.diagonal_eq_zero (h : A.On s) {i} (hi : i ∉ s) :
    A.diagonal i = 0 := by
  simp [diagonal, h.rows.eq_zero hi]

theorem ext_on (ha : A.On s) (hb : B.On s)
    (h : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) : A = B := by
  apply ext_apply; intro i j
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · exact h i hi j hj
    rw [ha.cols.eq_zero hj, hb.cols.eq_zero hj]
  rw [ha.rows.eq_zero hi, hb.rows.eq_zero hi]

end Support

section Projection

theorem pull_diagId_apply [DecidableEq ι] (A : HMat ι) (s : Finset ι) (i j) :
    A.pull (.diagId s) i j = if i ∈ s ∧ j ∈ s then A i j else 0 := by
  simp only [mat_pull, QMat.adj_diagId, QMat.mul_diagId_apply, QMat.diagId_mul_apply]
  by_cases hi : i ∈ s <;> simp [hi]

@[simp] theorem on_pull_diagId (A : HMat ι) (s : Finset ι) :
    (A.pull (.diagId s)).On s := on_pull A (QMat.cols_diagId s)

theorem On.pull_diagId (ha : A.On s) : A.pull (.diagId s) = A := by
  apply ext
  rw [mat_pull, QMat.adj_diagId, ha.rows.diagId_mul, ha.cols.mul_diagId]

theorem pull_diagId_eq_self : A.pull (.diagId s) = A ↔ A.On s :=
  ⟨fun h => h ▸ on_pull_diagId A s, On.pull_diagId⟩

@[simp] theorem pull_diagId_self (A : HMat ι) (s : Finset ι) :
    (A.pull (.diagId s)).pull (.diagId s) = A.pull (.diagId s) :=
  (on_pull_diagId A s).pull_diagId

theorem norm_pull_diagId_le (A : HMat ι) (s : Finset ι) :
    ‖A.pull (.diagId s)‖ ≤ ‖A‖ := by
  have h : ‖A.pull (.diagId s)‖^2 ≤ ‖A‖ * ‖A.pull (.diagId s)‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_pull, ← pull_adj, QMat.adj_diagId, pull_diagId_self]
    exact real_inner_le_norm _ _
  nlinarith [norm_nonneg A]

end Projection

section Coisometry

variable [Finite ι] {M : QMat ι κ}

theorem pull_push_eq (A : HMat ι) (h : M * M.adj = 1) :
    (A.pull M).push M = A := by
  rw [← pull_adj, ← pull_mul, h, pull_one]

theorem pull_le_pull_iff (h : M * M.adj = 1) :
    A.pull M ≤ B.pull M ↔ A ≤ B := by
  refine ⟨fun e => ?_, fun e => pull_mono M e⟩
  rw [← pull_push_eq A h, ← pull_push_eq B h]
  exact push_mono M e

theorem norm_pull_eq (A : HMat ι) (h : M * M.adj = 1) :
    ‖A.pull M‖ = ‖A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_pull, pull_push_eq _ h, real_inner_self_eq_norm_sq]

theorem tr_pull_eq (A : HMat ι) (h : M * M.adj = 1) :
    (A.pull M).tr = A.tr := by
  rw [tr, mat_pull, QMat.mul_assoc, QMat.tr_mul_comm, QMat.mul_assoc, h, QMat.mul_one]
  rfl

theorem norm_push_le (A : HMat κ) (h : M * M.adj = 1) :
    ‖A.push M‖ ≤ ‖A‖ := by
  have e : ‖A.push M‖ ^ 2 ≤ ‖A.push M‖ * ‖A‖ := by
    calc
      _ = inner ℝ ((A.push M).pull M) A := by rw [inner_pull, real_inner_self_eq_norm_sq]
      _ ≤ ‖(A.push M).pull M‖ * ‖A‖ := real_inner_le_norm ..
      _ = ‖A.push M‖ * ‖A‖ := by rw [norm_pull_eq _ h]
  nlinarith [norm_nonneg A]

theorem norm_select_le (A : HMat κ) {f : ι → κ} (hf : Function.Injective f) :
    ‖A.select f‖ ≤ ‖A‖ :=
  norm_push_le A (QMat.select_mul_adj hf)

end Coisometry

section
variable (s : Finset ι)

def restrL : HMat ι →L[ℝ] HMat s := selectL Subtype.val

@[simp] theorem restrL_apply (A : HMat ι) :
    restrL s A = restr A s := rfl

@[simp] theorem zero_restr :
    restr (0 : HMat ι) s = 0 := map_zero (restrL s)

@[simp] theorem add_restr (A B : HMat ι) :
    restr (A+B) s = restr A s + restr B s := map_add (restrL s) A B

@[simp] theorem neg_restr (A : HMat ι) :
    restr (-A) s = -restr A s := map_neg (restrL s) A

@[simp] theorem sub_restr (A B : HMat ι) :
    restr (A-B) s = restr A s - restr B s := map_sub (restrL s) A B

@[simp] theorem smul_restr (t : ℝ) (A : HMat ι) :
    restr (t • A) s = t • restr A s := map_smul (restrL s) t A

theorem sum_restr {α : Type*} (u : Finset α) (a : α → HMat ι) :
    restr (∑ i ∈ u, a i) s = ∑ i ∈ u, restr (a i) s := map_sum (restrL s) _ _

end

section Restriction

theorem restr_eq (A : HMat ι) (s : Finset ι) :
    A.restr s = A.push (.pick s) := rfl

@[simp] theorem mat_restr (A : HMat ι) (s : Finset ι) :
    (A.restr s).mat = QMat.pick s * A.mat * (QMat.pick s).adj := rfl

theorem restr_apply (A : HMat ι) (s : Finset ι) (i j) :
    A.restr s i j = A i j := select_apply ..

@[simp] theorem diagonal_restr (A : HMat ι) (s : Finset ι) (i) :
    (A.restr s).diagonal i = A.diagonal i := diagonal_select ..

theorem restr_mono (s : Finset ι) : Monotone (fun A => restr A s) :=
  select_mono _

theorem restr_nonneg (h : 0 ≤ A) (s : Finset ι) : 0 ≤ A.restr s :=
  select_nonneg h _

theorem norm_restr_le (A : HMat ι) (s : Finset ι) : ‖A.restr s‖ ≤ ‖A‖ :=
  norm_select_le _ Subtype.val_injective

@[simp] theorem pull_pick_restr (A : HMat s) : (A.pull (.pick s)).restr s = A :=
  pull_push_eq _ (QMat.pick_mul_adj s)

theorem restr_pull_pick (A : HMat ι) (s : Finset ι) :
    (A.restr s).pull (.pick s) = A.pull (.diagId s) := by
  rw [restr_eq, ← pull_adj, ← pull_mul, QMat.adj_mul_pick]

theorem On.restr_pull_pick (ha : A.On s) :
    (A.restr s).pull (.pick s) = A :=
  (HMat.restr_pull_pick ..).trans ha.pull_diagId

theorem On.restr_le_restr_iff (ha : A.On s) (hb : B.On s) :
    A.restr s ≤ B.restr s ↔ A ≤ B := by
  constructor
  · intro h
    rw [← ha.restr_pull_pick, ← hb.restr_pull_pick]
    exact pull_mono _ h
  exact fun h => restr_mono s h

theorem On.restr_nonneg_iff (ha : A.On s) :
    0 ≤ A.restr s ↔ 0 ≤ A := by
  rw [← zero_restr, (on_zero s).restr_le_restr_iff ha]

theorem On.norm_restr (ha : A.On s) : ‖A.restr s‖ = ‖A‖ := by
  rw [← norm_pull_eq _ (QMat.pick_mul_adj s), ha.restr_pull_pick]

theorem On.tr_restr (ha : A.On s) :
    (A.restr s).tr = A.tr := by
  rw [← tr_pull_eq _ (QMat.pick_mul_adj s), ha.restr_pull_pick]

@[simp] theorem on_pull_pick (A : HMat s) : (A.pull (.pick s)).On s :=
  on_pull _ (QMat.cols_pick _)

/-- Identify matrices on fewer axes with a subspace. -/
def supportedEquiv (s : Finset ι) : HMat s ≃ₗᵢ[ℝ] supported s where
  toFun A := ⟨A.pull (.pick s), on_pull_pick _⟩
  invFun A := A.val.restr s
  left_inv := pull_pick_restr
  right_inv A := Subtype.ext (On.restr_pull_pick A.property)
  map_add' _ _ := Subtype.ext (add_pull ..)
  map_smul' _ _ := Subtype.ext (smul_pull ..)
  norm_map' _ := norm_pull_eq _ (QMat.pick_mul_adj s)

@[simp] theorem supportedEquiv_apply_val (A : HMat s) :
    (supportedEquiv s A).val = A.pull (.pick s) := rfl

@[simp] theorem supportedEquiv_symm_apply (A : supported s) :
    (supportedEquiv s).symm A = A.val.restr s := rfl

theorem posDef_restr_iff : (A.restr s).PosDef ↔ A.PosDefOn s := by
  rw [restr_eq]
  constructor
  · intro h x hx hn
    have e : (QMat.pick s).adj * (QMat.pick s * x) = x := by
      rw [← QMat.mul_assoc, QMat.adj_mul_pick, hx.diagId_mul]
    have ne : QMat.pick s * x ≠ 0 := by
      intro h'
      apply hn
      rw [← e, h', QMat.mul_zero]
    rw [← e, ← push_quad]
    exact h ne
  · intro h x hn
    rw [push_quad]
    apply h ((QMat.cols_pick s).adj.mul x)
    intro h'
    apply hn
    calc
      x = QMat.pick s * ((QMat.pick s).adj * x) := by
        rw [← QMat.mul_assoc, QMat.pick_mul_adj, QMat.one_mul]
      _ = 0 := by rw [h', QMat.mul_zero]

end Restriction

section Identity

@[simp] theorem restr_diagId (s : Finset ι) :
    (diagId s).restr s = 1 := by
  apply ext
  rw [mat_restr, mat_diagId, (QMat.cols_pick s).mul_diagId,
    QMat.pick_mul_adj, mat_one]

@[simp] theorem one_pull_pick (s : Finset ι) :
    (1 : HMat s).pull (.pick s) = diagId s := by
  rw [← restr_diagId, (on_diagId _).restr_pull_pick]

theorem posDefOn_diagId (s : Finset ι) : (diagId s).PosDefOn s := by
  rw [← posDef_restr_iff, restr_diagId]
  exact posDef_one

theorem PosDefOn.nonneg (h : A.PosDefOn s) (hs : A.On s) : 0 ≤ A :=
  hs.restr_nonneg_iff.mp (posDef_restr_iff.mpr h).nonneg

@[simp] theorem diagId_nonneg (s : Finset ι) : 0 ≤ diagId s :=
  (posDefOn_diagId s).nonneg (on_diagId s)

@[simp] theorem tr_diagId (s : Finset ι) : (diagId s).tr = s.card :=
  QMat.tr_diagId _

theorem diagonal_diagId [DecidableEq ι] (s : Finset ι) (i) :
    (diagId s).diagonal i = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s <;> simp [diagonal, QMat.diagId_apply, hi]

@[simp] theorem diagId_univ [Fintype ι] : diagId (Finset.univ : Finset ι) = 1 :=
  ext QMat.diagId_univ

theorem diagId_eq_sum (s : Finset ι) :
    diagId s = ∑ i ∈ s, (QMat.unitCol i).cov := by
  apply ext; simp [QMat.diagId_eq_sum]

@[simp] theorem diagId_empty : diagId (∅ : Finset ι) = 0 := ext QMat.diagId_empty

theorem diagId_union [DecidableEq ι] (h : Disjoint s t) :
    diagId (s ∪ t) = diagId s + diagId t := by
  simp_rw [diagId_eq_sum]
  exact Finset.sum_union h

theorem diagId_sdiff [DecidableEq ι] (h : s ⊆ t) :
    diagId (t \ s) = diagId t - diagId s := by
  rw [eq_sub_iff_add_eq, ← diagId_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h]

theorem diagId_mono (h : s ⊆ t) : diagId s ≤ diagId t := by
  classical
  rw [← sub_nonneg, ← diagId_sdiff h]
  exact diagId_nonneg _

theorem On.le_norm_smul_diagId (h : A.On s) : A ≤ ‖A‖ • diagId s := by
  rw [← h.restr_le_restr_iff ((on_diagId _).smul _), smul_restr,
    restr_diagId, ← h.norm_restr]
  exact le_norm_smul_one _

end Identity

section PosDefOn

theorem PosDefOn.restr (h : A.PosDefOn s) : (A.restr s).PosDef :=
  posDef_restr_iff.mpr h

theorem PosDefOn.mono (h : A.PosDefOn t) (hs : s ⊆ t) : A.PosDefOn s :=
  fun _ hx => h (hx.mono hs)

theorem PosDefOn.of_le (h : A.PosDefOn s) (hab : A ≤ B) : B.PosDefOn s :=
  fun _ hx hn => (h hx hn).trans_le (hab _)

theorem PosDefOn.smul (h : A.PosDefOn s) {t : ℝ} (ht : 0 < t) :
    (t • A).PosDefOn s := by
  rw [← posDef_restr_iff, smul_restr]
  exact h.restr.smul ht

theorem PosDefOn.rat_smul (h : A.PosDefOn s) {t : ℚ} (ht : 0 < t) :
    (t • A).PosDefOn s := by
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  exact h.smul (by exact_mod_cast ht)

theorem PosDefOn.diagonal_pos (h : A.PosDefOn s) {i} (hi : i ∈ s) :
    0 < A.diagonal i := by
  simpa using h.restr.diagonal_pos ⟨i, hi⟩

theorem PosDef.posDefOn (h : A.PosDef) (s : Finset ι) : A.PosDefOn s :=
  fun _ _ hn => h hn

@[simp] theorem posDefOn_univ [Fintype ι] :
    A.PosDefOn Finset.univ ↔ A.PosDef :=
  ⟨fun h _ => h (QMat.rows_univ _), fun h => h.posDefOn _⟩

end PosDefOn

end HMat
end OAI.NumberTheory.BSD.RADCOM
