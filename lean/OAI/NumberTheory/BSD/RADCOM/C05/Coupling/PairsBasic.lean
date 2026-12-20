module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.KindsBasic

/-!
# Basic API for paired axes

* Sets of axes, disjointness, parts
* Coordinate projections
* Pairing and its form, including restriction to prefixes

See `Pairs.Valid` (dot notation on a validity hypothesis) as well as
`Pairs` namespace.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Pairs

variable {p : Pairs} {k : Kinds} {pool : Set ℕ} {c d : Bool} {m n i j : ℕ}

/-! ## Sets -/

theorem mem_axisSet : i ∈ p.axisSet c n ↔ ∃ a < n, p.axis c a = i := by
  simp [axisSet]

theorem mem_axisSet_fin : i ∈ p.axisSet c n ↔ ∃ a : Fin n, p.axis c a = i := by
  simp [mem_axisSet, Fin.exists_iff]

theorem mem_axes : i ∈ p.axes n ↔ ∃ c, i ∈ p.axisSet c n := by
  simp [axes]

theorem mem_axes_iff : i ∈ p.axes n ↔ ∃ c a, a < n ∧ p.axis c a = i := by
  simp only [mem_axes, mem_axisSet]

variable (p)

theorem axisSet_subset_axes (c n) : p.axisSet c n ⊆ p.axes n :=
  fun _ hi => mem_axes.mpr ⟨c, hi⟩

theorem axis_mem_axisSet (c) (hi : i < n) : p.axis c i ∈ p.axisSet c n :=
  mem_axisSet.mpr ⟨i, hi, rfl⟩

theorem axis_mem_axes (c) (hi : i < n) : p.axis c i ∈ p.axes n :=
  p.axisSet_subset_axes _ _ (p.axis_mem_axisSet c hi)

theorem axisSet_mono (c) : Monotone (p.axisSet c) :=
  fun _ _ h => Finset.image_subset_image (Finset.range_mono h)

theorem axes_mono : Monotone p.axes :=
  fun _ _ h => Finset.union_subset_union (p.axisSet_mono _ h) (p.axisSet_mono _ h)

@[simp] theorem axisSet_zero (c) : p.axisSet c 0 = ∅ := by simp [axisSet]
@[simp] theorem axes_zero : p.axes 0 = ∅ := by simp [axes]

theorem axisSet_succ (c n) :
    p.axisSet c (n+1) = insert (p.axis c n) (p.axisSet c n) := by
  simp [axisSet, Finset.range_add_one]

theorem axes_succ (n) :
    p.axes (n+1) = insert (p.axis false n) (insert (p.axis true n) (p.axes n)) := by
  rw [axes, axes, axisSet_succ, axisSet_succ, Finset.insert_union, Finset.union_insert]

theorem range_axis_fin (c n) :
    Set.range (fun i : Fin n => p.axis c i) = ↑(p.axisSet c n) :=
  Set.ext fun _ => mem_axisSet_fin.symm

variable {p}

theorem mem_work : i ∈ p.work pool ↔ i ∈ pool ∧ i ∉ p.pad ∧ ∀ c n, i ≠ p.axis c n := Iff.rfl

theorem work_subset (p : Pairs) (pool) : p.work pool ⊆ pool := fun _ hi => hi.1

theorem disjoint_pad {s : Finset ℕ} (hs : ↑s ⊆ p.work pool) :
    Disjoint s p.pad :=
  Finset.disjoint_left.mpr fun _ hi => (hs hi).2.1

theorem disjoint_axes {s : Finset ℕ} (hs : ↑s ⊆ p.work pool) (n) :
    Disjoint s (p.axes n) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨c, a, _, rfl⟩ := mem_axes_iff.mp hj
  exact (hs hi).2.2 _ _ rfl

namespace Valid

variable (hp : p.Valid k pool)
include hp

theorem axis_eq_axis : p.axis c i = p.axis d j ↔ c = d ∧ i = j := by
  constructor
  · intro h
    have e : c = d := by simpa [hp.kind_axis] using congrArg k h
    subst d
    exact ⟨rfl, hp.axis_injective _ h⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem axis_mem_axisSet_iff : p.axis c i ∈ p.axisSet d n ↔ c = d ∧ i < n := by
  simp [mem_axisSet, hp.axis_eq_axis, and_comm, eq_comm]

theorem axis_mem_axes_iff : p.axis c i ∈ p.axes n ↔ i < n := by
  simp only [mem_axes, hp.axis_mem_axisSet_iff, exists_eq_left']

theorem axis_fin_injective (c n) : Function.Injective (fun i : Fin n => p.axis c i) :=
  (hp.axis_injective _).comp Fin.val_injective

theorem axisSet_sub (c n) : ↑(p.axisSet c n) ⊆ pool := by
  intro i hi
  obtain ⟨_, _, rfl⟩ := mem_axisSet.mp hi
  exact hp.axis_mem ..

theorem axes_sub (n) : ↑(p.axes n) ⊆ pool := by
  intro i hi
  obtain ⟨c, hi⟩ := mem_axes.mp hi
  exact hp.axisSet_sub c n hi

theorem mono_axisSet (c n) : k.Mono c (p.axisSet c n) := by
  intro i hi
  obtain ⟨_, _, rfl⟩ := mem_axisSet.mp hi
  exact hp.kind_axis ..

theorem disjoint_axisSet (hne : c ≠ d) (m n) :
    Disjoint (p.axisSet c m) (p.axisSet d n) :=
  (hp.mono_axisSet ..).disjoint (hp.mono_axisSet ..) hne

theorem part_axes (c n) : k.part c (p.axes n) = p.axisSet c n := by
  ext i
  rw [Kinds.mem_part, mem_axes]
  constructor
  · rintro ⟨⟨d, hi⟩, rfl⟩
    rwa [hp.mono_axisSet _ _ hi]
  · intro hi
    exact ⟨⟨c, hi⟩, hp.mono_axisSet _ _ hi⟩

theorem disjoint_axes_pad (n) : Disjoint (p.axes n) p.pad := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi
  obtain ⟨_, _, _, rfl⟩ := mem_axes_iff.mp hi
  exact hp.axis_notMem_pad _ _

theorem disjoint_axisSet_pad (c n) : Disjoint (p.axisSet c n) p.pad :=
  (hp.disjoint_axes_pad n).mono_left (p.axisSet_subset_axes ..)

theorem card_axisSet (c n) : (p.axisSet c n).card = n := by
  rw [axisSet, Finset.card_image_of_injective _ (hp.axis_injective _), Finset.card_range]

theorem card_axes (n) : (p.axes n).card = 2 * n := by
  rw [axes, Finset.card_union_of_disjoint (hp.disjoint_axisSet (by decide) _ _),
    hp.card_axisSet, hp.card_axisSet, two_mul]

end Valid

/-! ## Projection and pairing: supports and entries -/

variable (p) {α : Type}

theorem proj_apply (c n) (a : Fin n) (i) :
    p.proj c n a i = if p.axis c a = i then 1 else 0 := by
  rw [proj, QMat.select_apply]

theorem proj_mul_apply (c n) (A : QMat ℕ α) (a : Fin n) (i) :
    (p.proj c n * A) a i = A (p.axis c a) i :=
  QMat.select_mul_apply ..

theorem mul_adj_proj_apply (A : QMat α ℕ) (c n) (i) (a : Fin n) :
    (A * (p.proj c n).adj) i a = A i (p.axis c a) :=
  QMat.mul_adj_select_apply ..

theorem select_proj (c) (h : m ≤ n) :
    QMat.select (Fin.castLE h) * p.proj c n = p.proj c m :=
  QMat.select_mul ..

theorem cols_proj (c n) : (p.proj c n).Cols (p.axisSet c n) :=
  QMat.cols_select fun i => p.axis_mem_axisSet _ i.isLt

theorem entries_proj (c n) (F : QField) : (p.proj c n).EntriesIn F :=
  QMat.entriesIn_select _ _

theorem rows_pairing (n) : (p.pairing n).Rows (p.axisSet false n) :=
  (p.cols_proj ..).adj.mul _

theorem cols_pairing (n) : (p.pairing n).Cols (p.axisSet true n) :=
  (p.cols_proj ..).mul _

theorem on_pairing (n) : (p.pairing n).On (p.axes n) :=
  ⟨(p.rows_pairing n).mono (p.axisSet_subset_axes ..),
   (p.cols_pairing n).mono (p.axisSet_subset_axes ..)⟩

theorem entries_pairing (n) (F : QField) : (p.pairing n).EntriesIn F :=
  (p.entries_proj _ _ F).adj.mul (p.entries_proj _ _ F)

theorem on_form (n) : (p.form n).On (p.axes n) :=
  (p.on_pairing n).add (p.on_pairing n).adj

theorem entries_form (n) (F : QField) : (p.form n).EntriesIn F :=
  (p.entries_pairing n F).add (p.entries_pairing n F).adj

variable {p}

namespace Valid

variable (hp : p.Valid k pool)
include hp

theorem graded_proj (c n) (F : QField) :
    (p.proj c n).Graded (fun _ => F) (fun _ => c) k :=
  QMat.Graded.select fun _ => hp.kind_axis _ _

theorem kind_of_pairing_ne (hn : p.pairing n i j ≠ 0) :
    k i = false ∧ k j = true :=
  ⟨hp.mono_axisSet _ _ (p.rows_pairing n hn),
   hp.mono_axisSet _ _ (p.cols_pairing n hn)⟩

theorem form_apply_of_same (n) (h : k i = k j) : p.form n i j = 0 := by
  have h₀ : ∀ a b, k a = k b → p.pairing n a b = 0 := by
    intro a b hab
    by_contra ne
    obtain ⟨ha, hb⟩ := hp.kind_of_pairing_ne ne
    simp [ha, hb] at hab
  rw [mat_form, QMat.add_apply, QMat.adj_apply, h₀ _ _ h, h₀ _ _ h.symm, star_zero, add_zero]

/-! ## Products of projections and pairing -/

theorem proj_mul_adj (c n) : p.proj c n * (p.proj c n).adj = 1 :=
  QMat.select_mul_adj (hp.axis_fin_injective ..)

theorem adj_mul_proj (c n) :
    (p.proj c n).adj * p.proj c n = QMat.diagId (p.axisSet c n) :=
  QMat.adj_mul_select (hp.axis_fin_injective ..) (p.range_axis_fin ..)

theorem proj_mul_adj_of_le (c) (h : m ≤ n) :
    p.proj c m * (p.proj c n).adj = QMat.select (Fin.castLE h) := by
  rw [← p.select_proj c h, QMat.mul_assoc, hp.proj_mul_adj, QMat.mul_one]

theorem proj_mul_adj_of_ne (h : c ≠ d) (m n) :
    p.proj c m * (p.proj d n).adj = 0 :=
  QMat.mul_eq_zero_of_disjoint_support (p.cols_proj ..) (p.cols_proj ..).adj
    (hp.disjoint_axisSet h m n)

theorem proj_mul_pairing (h : m ≤ n) : p.proj false m * p.pairing n = p.proj true m := by
  rw [pairing, ← QMat.mul_assoc, hp.proj_mul_adj_of_le _ h, select_proj]

theorem proj_mul_pairing_eq_zero (m n) : p.proj true m * p.pairing n = 0 := by
  rw [pairing, ← QMat.mul_assoc, hp.proj_mul_adj_of_ne (by decide), QMat.zero_mul]

theorem proj_mul_adj_pairing (h : m ≤ n) :
    p.proj true m * (p.pairing n).adj = p.proj false m := by
  rw [pairing, QMat.adj_mul, QMat.adj_adj,
    ← QMat.mul_assoc, hp.proj_mul_adj_of_le _ h, select_proj]

theorem proj_mul_adj_pairing_eq_zero (m n) : p.proj false m * (p.pairing n).adj = 0 := by
  rw [pairing, QMat.adj_mul, ← QMat.mul_assoc,
    hp.proj_mul_adj_of_ne (by decide), QMat.zero_mul]

theorem pairing_mul_adj_proj (h : m ≤ n) :
    p.pairing n * (p.proj true m).adj = (p.proj false m).adj := by
  rw [← hp.proj_mul_adj_pairing h, QMat.adj_mul, QMat.adj_adj]

theorem pairing_mul_adj_proj_eq_zero (n m) : p.pairing n * (p.proj false m).adj = 0 := by
  rw [pairing, QMat.mul_assoc, hp.proj_mul_adj_of_ne (by decide), QMat.mul_zero]

theorem proj_mul_form (c) (h : m ≤ n) :
    p.proj c m * (p.form n).mat = p.proj (!c) m := by
  rw [mat_form, QMat.mul_add]
  cases c
  · rw [hp.proj_mul_pairing h, hp.proj_mul_adj_pairing_eq_zero, add_zero]; rfl
  · rw [hp.proj_mul_pairing_eq_zero, hp.proj_mul_adj_pairing h, zero_add]; rfl

theorem form_mul_adj_proj (c) (h : m ≤ n) :
    (p.form n).mat * (p.proj c m).adj = (p.proj (!c) m).adj := by
  rw [← hp.proj_mul_form _ h, QMat.adj_mul, HMat.adj_mat]

theorem pairing_mul_adj (n) :
    p.pairing n * (p.pairing n).adj = QMat.diagId (p.axisSet false n) := by
  rw [pairing, QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc,
    ← QMat.mul_assoc (p.proj true n), hp.proj_mul_adj, QMat.one_mul, hp.adj_mul_proj]

theorem adj_mul_pairing (n) :
    (p.pairing n).adj * p.pairing n = QMat.diagId (p.axisSet true n) := by
  rw [pairing, QMat.adj_mul, QMat.adj_adj, QMat.mul_assoc,
    ← QMat.mul_assoc (p.proj false n), hp.proj_mul_adj, QMat.one_mul, hp.adj_mul_proj]

theorem diagId_axes (n) :
    QMat.diagId (p.axes n) = QMat.diagId (p.axisSet false n) + QMat.diagId (p.axisSet true n) :=
  congrArg HMat.mat (HMat.diagId_union (hp.disjoint_axisSet (by decide : false ≠ true) n n))

theorem diagId_mul_pairing (h : m ≤ n) :
    QMat.diagId (p.axes m) * p.pairing n = p.pairing m := by
  rw [hp.diagId_axes,
    ← hp.adj_mul_proj, ← hp.adj_mul_proj, QMat.add_mul, QMat.mul_assoc,
    QMat.mul_assoc, hp.proj_mul_pairing h, hp.proj_mul_pairing_eq_zero,
    QMat.mul_zero, add_zero]
  rfl

theorem pairing_mul_diagId (h : m ≤ n) :
    p.pairing n * QMat.diagId (p.axes m) = p.pairing m := by
  rw [hp.diagId_axes,
    ← hp.adj_mul_proj, ← hp.adj_mul_proj, QMat.mul_add, ← QMat.mul_assoc,
    ← QMat.mul_assoc (p.pairing n) (p.proj true m).adj, hp.pairing_mul_adj_proj_eq_zero,
    hp.pairing_mul_adj_proj h, QMat.zero_mul, zero_add]
  rfl

theorem diagId_mul_form (h : m ≤ n) :
    QMat.diagId (p.axes m) * (p.form n).mat = (p.form m).mat := by
  rw [mat_form, mat_form, QMat.mul_add, hp.diagId_mul_pairing h]
  congr 1
  rw [← hp.pairing_mul_diagId h, QMat.adj_mul, QMat.adj_diagId]

theorem form_mul_diagId (h : m ≤ n) :
    (p.form n).mat * QMat.diagId (p.axes m) = (p.form m).mat := by
  simpa only [QMat.adj_mul, QMat.adj_diagId, HMat.adj_mat]
    using congrArg QMat.adj (hp.diagId_mul_form h)

theorem form_mul_form (h : m ≤ n) :
    (p.form m).mat * (p.form n).mat = QMat.diagId (p.axes m) := by
  rw [mat_form, pairing, QMat.add_mul, QMat.adj_mul, QMat.adj_adj,
    QMat.mul_assoc, QMat.mul_assoc, hp.proj_mul_form _ h, hp.proj_mul_form _ h,
    Bool.not_true, Bool.not_false, hp.adj_mul_proj, hp.adj_mul_proj, hp.diagId_axes]

theorem form_apply_axis (n c) (h : i < n) (j) :
    p.form n (p.axis c i) j = if p.axis (!c) i = j then 1 else 0 := by
  let a : Fin n := ⟨i,h⟩
  rw [← p.proj_mul_apply c n _ a j, hp.proj_mul_form _ le_rfl, proj_apply]

theorem pairing_apply_axis (n) (h : i < n) (j) :
    p.pairing n (p.axis false i) j = if p.axis true i = j then 1 else 0 := by
  let a : Fin n := ⟨i,h⟩
  rw [← p.proj_mul_apply false n _ a j, hp.proj_mul_pairing le_rfl, proj_apply]

end Valid

end OAI.NumberTheory.BSD.RADCOM.C05.Pairs
