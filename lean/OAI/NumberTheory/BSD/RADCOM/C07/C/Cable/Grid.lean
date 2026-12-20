module
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Diag.Matrix

/-!
# Diagonal grids with irrelevant coordinates

To multiplex several exterior products we use a common redundant
parameter `c` (all the widths on all the axes). The projection
`diag S c` uses only the relevant axes.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

abbrev Widths := ℕ → ℚ

def Above (b : ℚ) (c : Widths) : Prop :=
  ∀ i, b < c i

def diag (S : Finset ℕ) (c : Widths) : HMat ℕ :=
  HMat.diagOn S (fun i => c i)

def step (c : Widths) (i : ℕ) (q : ℚ) : Widths :=
  fun j => if j = i then c j + q else c j

def grid (S : Finset ℕ) (b : ℚ) : Set (HMat ℕ) :=
  {A | ∃ c, Above b c ∧ A = diag S c}

def hull (S : Finset ℕ) (b : ℚ) : Set (HMat ℕ) :=
  Pen.hull S (grid S b)

/-- Restore redundant widths from a reference vector. -/
def diagLift (S : Finset ℕ) (base : Widths) (A : HMat ℕ) : Widths :=
  fun i => if i ∈ S then Classical.epsilon (fun q : ℚ => (q : ℝ) = A.diagonal i)
           else base i

variable {S U : Finset ℕ} {c : Widths} {b b' : ℚ} {i : ℕ} {q : ℚ} {A : HMat ℕ}

lemma Above.mono (h : Above b c) (le : b' ≤ b) : Above b' c :=
  fun i => le.trans_lt (h i)

@[simp] lemma step_self (c i q) : step c i q i = c i + q := ite_eq_left rfl

lemma step_of_ne (c : Widths) {j} (hne : j ≠ i) (q) :
    step c i q j = c j := ite_eq_right hne

lemma Above.step (h : Above b c) (i) (hq : 0 ≤ q) : Above b (step c i q) := by
  intro j
  by_cases he : j = i
  · subst j; rw [step_self]
    exact (h i).trans_le (le_add_of_nonneg_right hq)
  · rw [step_of_ne c he]; exact h j

lemma width_diag (S c) : (diag S c).Width S := .diagOn_rat ..

lemma d_diag (S c) : (diag S c).Diagonal := .diagOn ..

@[simp] lemma diagonal_diag (S c i) :
    (diag S c).diagonal i = if i ∈ S then (c i : ℝ) else 0 := HMat.diagonal_diagOn ..

lemma diag_step (hi : i ∈ S) (c q) :
    diag S (step c i q) = diag S c + q • HMat.diagId {i} := by
  apply (d_diag ..).ext ((d_diag ..).add ((.diagId _ : HMat.Diagonal _).rat_smul _))
  intro j
  rw [HMat.diagonal_add, HMat.diagonal_rat_smul]
  by_cases he : j = i
  · subst j; simp [hi, HMat.diagonal_diagId]
  · simp [HMat.diagonal_diagId, he, step_of_ne c he]

lemma diag_step' (hi : i ∉ S) (c q) : diag S (step c i q) = diag S c := by
  apply (d_diag ..).ext (d_diag ..)
  intro j
  by_cases he : j = i
  · subst j; simp [hi]
  · simp [step_of_ne c he]

lemma diag_union (hd : Disjoint S U) (c) :
    diag (S ∪ U) c = diag S c + diag U c := by
  apply (d_diag ..).ext ((d_diag ..).add (d_diag ..))
  intro i
  rw [HMat.diagonal_add]
  by_cases hi : i ∈ S
  · simp [hi, Finset.disjoint_left.mp hd hi]
  · simp [hi]

lemma diag_singleton (i c) :
    diag {i} c = c i • HMat.diagId {i} := by
  apply (d_diag ..).ext ((.diagId _ : HMat.Diagonal _).rat_smul _)
  intro j
  rw [HMat.diagonal_rat_smul]
  by_cases he : j = i
  · subst j; simp [HMat.diagonal_diagId]
  · simp [he, HMat.diagonal_diagId]

lemma diagLift_diag_app (S base c i) :
    diagLift S base (diag S c) i = if i ∈ S then c i else base i := by
  by_cases hi : i ∈ S
  · simp only [diagLift, hi, diagonal_diag, ite_true]
    exact Rat.cast_injective (α := ℝ) (Classical.epsilon_spec (show ∃ q : ℚ, (q:ℝ) = c i from ⟨_,rfl⟩))
  · simp [diagLift, hi]

lemma diagLift_self (S c) : diagLift S c (diag S c) = c := by
  funext i; simp [diagLift_diag_app]

lemma diagLift_step (h : A ∈ grid S b) (hi : i ∈ S) (base q) :
    diagLift S base (A + q • HMat.diagId {i}) = step (diagLift S base A) i q := by
  obtain ⟨c,-,rfl⟩ := h
  rw [← diag_step hi]
  funext j
  by_cases he : j = i
  · subst j; simp [diagLift_diag_app, hi]
  · simp [diagLift_diag_app, step_of_ne _ he]

lemma diag_diagLift (h : A ∈ grid S b) (base) :
    diag S (diagLift S base A) = A := by
  obtain ⟨c,-,rfl⟩ := h
  apply (d_diag ..).ext (d_diag ..)
  intro i
  by_cases hi : i ∈ S <;> simp [diagLift_diag_app, hi]

lemma Above.diagLift (h : Above b c) (ha : A ∈ grid S b) : Above b (diagLift S c A) := by
  obtain ⟨c',hc',rfl⟩ := ha
  intro i
  rw [diagLift_diag_app]
  split
  · exact hc' i
  · exact h i

lemma Above.mem_grid (h : Above b c) (S) : diag S c ∈ grid S b :=
  ⟨_, h, rfl⟩

lemma grid_nonempty (S b) : (grid S b).Nonempty :=
  let h : Above b (fun _ => b+1) := fun _ => lt_add_one b
  ⟨_, h.mem_grid S⟩

lemma grid_diag (h : A ∈ grid S b) : A.Diagonal := by
  obtain ⟨_,_,rfl⟩ := h; exact d_diag ..

private lemma min_width (h : Above b c) (S : Finset ℕ) :
    ∃ q : ℚ, 0 < q ∧ ∀ i ∈ S, q < c i - b := by
  induction S using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert i S _ ih =>
    obtain ⟨q,hq,hle⟩ := ih
    obtain ⟨q',hp,hi⟩ := exists_between (sub_pos.mpr (h i))
    refine ⟨min q q', lt_min hq hp, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact (min_le_right ..).trans_lt hi
    · exact (min_le_left ..).trans_lt (hle j hj)

lemma grid_grid (S b) : Pen.Grid S (grid S b) where
  width := by rintro _ ⟨_,_,rfl⟩; exact width_diag ..
  step := by
    rintro _ i ⟨c,hc,rfl⟩ hi q hq
    rw [← diag_step hi]
    exact (hc.step i hq).mem_grid S
  lower := by
    rintro _ ⟨c,hc,rfl⟩
    obtain ⟨q,hq,hle⟩ := min_width hc S
    refine ⟨q,hq,fun i => if i ∈ S then c i - q else c i, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ S
      · simp [hi, lt_sub_comm.mp (hle i hi)]
      · simp [hi, hc i]
    apply ((d_diag ..).sub ((.diagId _ : HMat.Diagonal _).rat_smul _)).ext (d_diag ..)
    intro i
    by_cases hi : i ∈ S <;>
      simp [hi, HMat.diagonal_sub, HMat.diagonal_rat_smul, HMat.diagonal_diagId]

lemma hull_domain (S b) : Pen.Domain S (hull S b) :=
  (grid_grid S b).hull

lemma grid_cofinal (S b) : Pen.Cofinal S (grid S b) :=
  (grid_grid S b).cofinal (grid_nonempty ..)

lemma grid_subset_hull : grid S b ⊆ hull S b :=
  fun _ h => ⟨(grid_grid ..).width h, _, h, le_rfl⟩

lemma Above.mem_hull (h : Above b c) (S) : diag S c ∈ hull S b :=
  grid_subset_hull (h.mem_grid S)

lemma hull_nonempty (S b) : (hull S b).Nonempty :=
  (grid_nonempty ..).mono grid_subset_hull

end OAI.NumberTheory.BSD.RADCOM.Braid
