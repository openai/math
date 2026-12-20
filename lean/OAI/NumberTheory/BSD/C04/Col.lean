module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Basic.Countable.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD

open Function

/-- A primitive integral column. Primitivity means the entries generate
the unit ideal. -/
structure Col (ι : Type*) where
  val : ι →₀ ℤ
  prim : Ideal.span (Set.range val) = ⊤

variable {ι κ σ : Type*}

namespace Col

/-- Entry of a column. -/
def entry (c : Col ι) (i : ι) : ℤ := c.val i

instance : CoeFun (Col ι) fun _ => ι → ℤ := ⟨entry⟩

@[simp] theorem val_apply (c : Col ι) (i : ι) : c.val i = c i := rfl

theorem val_injective : Injective (@val ι) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h; cases h; rfl

@[ext]
theorem ext {c d : Col ι} (h : ∀ i, c i = d i) : c = d :=
  val_injective (Finsupp.ext h)

theorem prim_le (c : Col ι) (I : Ideal ℤ) (h : ∀ i, c i ∈ I) : I = ⊤ := by
  apply top_unique
  rw [← c.prim]
  exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h)

theorem exists_ne_zero (c : Col ι) : ∃ i, c i ≠ 0 := by
  by_contra! h
  exact bot_ne_top (c.prim_le ⊥ fun i => by simp [h])

/-- A coefficient equal to one verifies primitivity. -/
theorem prim_of_eq_one {x : ι →₀ ℤ} (i : ι) (hi : x i = 1) :
    Ideal.span (Set.range x) = ⊤ :=
  (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨i, hi⟩)

/-- Support of a column. -/
def support (c : Col ι) : Finset ι := c.val.support

@[simp]
theorem mem_support {c : Col ι} {i : ι} : i ∈ c.support ↔ c i ≠ 0 :=
  Finsupp.mem_support_iff

theorem support_nonempty (c : Col ι) : c.support.Nonempty := by
  obtain ⟨i, hi⟩ := c.exists_ne_zero
  exact ⟨i, mem_support.mpr hi⟩

/-- Column with coefficients in `R`. -/
def vec (c : Col ι) (R : Type*) [IntCast R] : ι → R := fun i => (c i : R)

@[simp]
theorem vec_apply (c : Col ι) (R : Type*) [IntCast R] (i : ι) :
    c.vec R i = (c i : R) := rfl

@[simp]
theorem vec_ne_zero (c : Col ι) (R : Type*) [AddGroupWithOne R] [CharZero R] :
    c.vec R ≠ 0 := by
  intro h
  obtain ⟨i, hi⟩ := c.exists_ne_zero
  simpa [hi] using congrFun h i

theorem vec_injective (R : Type*) [AddGroupWithOne R] [CharZero R] :
    Injective (fun c : Col ι => c.vec R) :=
  fun _ _ h => ext fun i => Int.cast_injective (α := R) (congrFun h i)

instance : Neg (Col ι) where
  neg c := ⟨-c.val, c.prim_le _ (by
    intro i
    apply neg_mem_iff.mp
    exact Ideal.subset_span ⟨i, rfl⟩)⟩

@[simp]
theorem neg_apply (c : Col ι) (i : ι) : (-c) i = -c i := rfl

instance : InvolutiveNeg (Col ι) where
  neg_neg c := ext fun i => neg_neg (c i)

@[simp]
theorem vec_neg (c : Col ι) (R : Type*) [AddGroupWithOne R] :
    (-c).vec R = -c.vec R :=
  funext fun _ => Int.cast_neg _

@[simp]
theorem support_neg (c : Col ι) : (-c).support = c.support := by
  ext; simp

@[simp]
theorem neg_ne (c : Col ι) : -c ≠ c := by
  intro h
  obtain ⟨i, hi⟩ := c.exists_ne_zero
  have : -c i = c i := congrArg (fun v : Col ι => v i) h
  omega

/-- Zero extension. -/
def pad (c : Col ι) (e : ι ↪ κ) : Col κ where
  val := c.val.embDomain e
  prim := c.prim_le _ (fun i => Ideal.subset_span ⟨e i, Finsupp.embDomain_apply_self ..⟩)

@[simp]
theorem pad_apply (c : Col ι) (e : ι ↪ κ) (i : ι) :
    c.pad e (e i) = c i := Finsupp.embDomain_apply_self ..

theorem pad_apply_of_notMem (c : Col ι) (e : ι ↪ κ) {j : κ} (hj : j ∉ Set.range e) :
    c.pad e j = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hj

@[simp]
theorem support_pad (c : Col ι) (e : ι ↪ κ) :
    (c.pad e).support = c.support.map e := rfl

theorem pad_injective (e : ι ↪ κ) : Injective (fun c => pad c e) := by
  intro c d h
  ext i
  rw [← pad_apply c e i, ← pad_apply d e i, show c.pad e = d.pad e from h]

@[simp]
theorem pad_inj (e : ι ↪ κ) {c d : Col ι} :
    c.pad e = d.pad e ↔ c = d := (pad_injective e).eq_iff

@[simp]
theorem pad_refl (c : Col ι) : c.pad (.refl _) = c :=
  ext fun i => pad_apply c (.refl _) i

theorem pad_neg (c : Col ι) (e : ι ↪ κ) :
    (-c).pad e = -(c.pad e) := by
  ext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h; simp
  · simp [pad_apply_of_notMem _ _ h]

theorem pad_pad (c : Col ι) (e : ι ↪ κ) (f : κ ↪ σ) :
    (c.pad e).pad f = c.pad (e.trans f) := by
  ext k
  by_cases h : k ∈ Set.range (e.trans f)
  · obtain ⟨i, rfl⟩ := h
    rw [pad_apply c]
    exact (pad_apply (c.pad e) f (e i)).trans (pad_apply ..)
  · rw [pad_apply_of_notMem _ _ h]
    by_cases hk : k ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hk
      rw [pad_apply]
      exact pad_apply_of_notMem _ _ (by rintro ⟨i, rfl⟩; exact h ⟨i, rfl⟩)
    · exact pad_apply_of_notMem _ _ hk

theorem mem_range_pad (e : ι ↪ κ) (c : Col κ) :
    c ∈ Set.range (fun d => pad d e) ↔ (c.support : Set κ) ⊆ Set.range e := by
  constructor
  · rintro ⟨d, rfl⟩ j hj
    change j ∈ (d.pad e).support at hj
    rw [support_pad, Finset.mem_map] at hj
    exact ⟨hj.choose, hj.choose_spec.2⟩
  intro h
  have hz (j) (hj : j ∉ Set.range e) : c j = 0 := by
    by_contra h'
    exact hj (h (mem_support.mpr h'))
  let x := Finsupp.comapDomain e c.val e.injective.injOn
  have hx (i) : x i = c (e i) := Finsupp.comapDomain_apply ..
  have prim : Ideal.span (Set.range x) = ⊤ := c.prim_le _ (by
    intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hj
      exact Ideal.subset_span ⟨i, hx i⟩
    · simp [hz j hj])
  refine ⟨⟨x, prim⟩, ?_⟩
  dsimp only
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [pad_apply]; exact hx _
  · rw [pad_apply_of_notMem _ _ hj, hz _ hj]

/-- Coordinate axis. -/
def axis (i : ι) : Col ι :=
  ⟨Finsupp.single i 1, prim_of_eq_one i (by simp)⟩

theorem axis_apply [DecidableEq ι] (i j : ι) :
    axis i j = if j = i then 1 else 0 := by
  change Finsupp.single i 1 j = _
  simp [Finsupp.single_apply, eq_comm]

@[simp] theorem axis_self (i : ι) : axis i i = 1 :=
  Finsupp.single_eq_same

theorem axis_of_ne {i j : ι} (h : j ≠ i) : axis i j = 0 := by
  classical
  rw [axis_apply, ite_eq_right h]

theorem axis_injective : Injective (@axis ι) := by
  intro i j h
  by_contra hne
  have := axis_self i
  rw [h, axis_of_ne hne] at this
  exact zero_ne_one this

@[simp]
theorem support_axis (i : ι) : (axis i).support = {i} := by
  classical
  ext; simp [axis_apply]

theorem vec_axis [DecidableEq ι] (i : ι) (R : Type*) [AddGroupWithOne R] :
    (axis i).vec R = Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [axis_apply, h]

theorem pad_axis (i : ι) (e : ι ↪ κ) : (axis i).pad e = axis (e i) := by
  classical
  ext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i', rfl⟩ := h
    simp [axis_apply]
  · rw [pad_apply_of_notMem _ _ h, axis_of_ne (by rintro rfl; exact h ⟨_, rfl⟩)]

open Classical in
/-- Sum of distinct axes. On the diagonal returns the common axis. -/
def pair (i j : ι) : Col ι :=
  if h : i = j then axis i else
    ⟨(axis i).val + (axis j).val, prim_of_eq_one i (by simp [axis_of_ne h])⟩

open Classical in
/-- Difference of distinct axes. On the diagonal returns the common axis. -/
def diff (i j : ι) : Col ι :=
  if h : i = j then axis i else
    ⟨(axis i).val - (axis j).val, prim_of_eq_one i (by simp [axis_of_ne h])⟩

@[simp]
theorem pair_self (i : ι) : pair i i = axis i := by simp [pair]

theorem pair_apply {i j : ι} (h : i ≠ j) (k : ι) :
    pair i j k = axis i k + axis j k := by
  unfold pair
  rw [dite_eq_right h]; rfl

theorem vec_pair {i j : ι} (h : i ≠ j) (R : Type*) [AddGroupWithOne R] :
    (pair i j).vec R = (axis i).vec R + (axis j).vec R := by
  funext k
  simp [pair_apply h]

theorem pad_pair (i j : ι) (e : ι ↪ κ) :
    (pair i j).pad e = pair (e i) (e j) := by
  by_cases h : i = j
  · simp [h, pad_axis]
  ext k
  rw [pair_apply (e.injective.ne h), ← pad_axis, ← pad_axis]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨_, rfl⟩ := hk
    simp [pair_apply h]
  · simp [pad_apply_of_notMem _ _ hk]

@[simp]
theorem diff_self (i : ι) : diff i i = axis i := by simp [diff]

theorem diff_apply {i j : ι} (h : i ≠ j) (k : ι) :
    diff i j k = axis i k - axis j k := by
  unfold diff
  rw [dite_eq_right h]; rfl

theorem vec_diff {i j : ι} (h : i ≠ j) (R : Type*) [AddGroupWithOne R] :
    (diff i j).vec R = (axis i).vec R - (axis j).vec R := by
  funext k
  simp [diff_apply h]

theorem pad_diff (i j : ι) (e : ι ↪ κ) :
    (diff i j).pad e = diff (e i) (e j) := by
  by_cases h : i = j
  · simp [h, pad_axis]
  ext k
  rw [diff_apply (e.injective.ne h), ← pad_axis, ← pad_axis]
  by_cases hk : k ∈ Set.range e
  · obtain ⟨_, rfl⟩ := hk
    simp [diff_apply h]
  · simp [pad_apply_of_notMem _ _ hk]

theorem pair_comm (i j : ι) : pair i j = pair j i := by
  by_cases h : i = j
  · rw [h]
  ext; rw [pair_apply h, pair_apply (Ne.symm h), add_comm]

theorem diff_swap {i j : ι} (h : i ≠ j) : diff j i = -diff i j := by
  ext; rw [neg_apply, diff_apply h, diff_apply h.symm, neg_sub]

instance [Countable ι] : Countable (Col ι) := val_injective.countable

/-- Parallel signed columns (same up to sign). -/
def Parallel (c d : Col ι) : Prop := c = d ∨ c = -d

namespace Parallel
variable {c d b : Col ι}

@[refl, simp] theorem refl (c : Col ι) : c.Parallel c := .inl rfl

@[symm] theorem symm (h : c.Parallel d) : d.Parallel c :=
  h.imp Eq.symm (fun h => by rw [h, neg_neg])

theorem trans (h : c.Parallel d) (h' : d.Parallel b) : c.Parallel b := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> simp [Parallel]

theorem congr (h : c.Parallel d) {α : Sort*} (f : Col ι → α) (hf : ∀ x, f (-x) = f x) :
    f c = f d :=
  h.elim (congrArg f) (fun e => (congrArg f e).trans (hf d))

@[simp] theorem neg_left : (-c).Parallel d ↔ c.Parallel d :=
  ⟨(symm (.inr rfl) : c.Parallel (-c)).trans, (show (-c).Parallel c from .inr rfl).trans⟩

@[simp] theorem neg_right : c.Parallel (-d) ↔ c.Parallel d :=
  ⟨fun h => h.trans (.inr rfl), fun h => h.trans (symm (.inr rfl))⟩

@[simp] theorem pad_iff (e : ι ↪ κ) :
    (c.pad e).Parallel (d.pad e) ↔ c.Parallel d := by
  simp [Parallel, ← pad_neg]

theorem pad (h : c.Parallel d) (e : ι ↪ κ) :
    (c.pad e).Parallel (d.pad e) := (pad_iff e).2 h

end Parallel

/-- Identifying signed walls under simultaneous negation. -/
def wallSetoid (ι : Type*) : Setoid (Col ι × ℤ) where
  r a b := a = b ∨ a = -b
  iseqv := {
    refl := fun _ => .inl rfl
    symm := by
      rintro a b (rfl|rfl)
      · exact .inl rfl
      · exact .inr (neg_neg _).symm
    trans := by
      rintro a b d (rfl|rfl) (rfl|rfl)
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl (neg_neg _)
  }

end Col

/-- A wall: a column with a label, up to simultaneous sign. -/
def Wall (ι : Type*) := Quotient (Col.wallSetoid ι)

/-- The wall of a signed column, at an integer label. -/
def Col.wall (c : Col ι) (j : ℤ) : Wall ι :=
  Quotient.mk _ (c, j)

theorem Col.wall_eq_wall {c d : Col ι} {i j : ℤ} :
    c.wall i = d.wall j ↔ (c = d ∧ i = j) ∨ (c = -d ∧ i = -j) := by
  unfold wall Wall
  rw [Quotient.eq]
  change ((c,i) = (d,j) ∨ (c,i) = (-d,-j)) ↔ _
  simp only [Prod.mk.injEq]

@[simp] theorem Col.wall_neg (c : Col ι) (i : ℤ) :
    (-c).wall i = c.wall (-i) :=
  wall_eq_wall.2 (.inr ⟨rfl, (neg_neg _).symm⟩)

theorem Col.wall_injective (c : Col ι) : Injective c.wall :=
  fun _ _ h => (wall_eq_wall.mp h).elim And.right fun h' => (neg_ne c h'.1.symm).elim

@[simp] theorem Col.wall_inj (c : Col ι) {i j : ℤ} :
    c.wall i = c.wall j ↔ i = j := c.wall_injective.eq_iff

namespace Wall

@[elab_as_elim, cases_eliminator]
theorem inductionOn {P : Wall ι → Prop} (w : Wall ι) (h : ∀ c i, P (Col.wall c i)) : P w :=
  Quotient.inductionOn w fun _ => h _ _

/-- Chosen signed column of a wall. -/
def col (w : Wall ι) : Col ι := (Quotient.out w).1
/-- Chosen signed label of a wall. -/
def label (w : Wall ι) : ℤ := (Quotient.out w).2

@[simp] theorem wall_col (w : Wall ι) : w.col.wall w.label = w :=
  Quotient.out_eq _

theorem col_parallel (c : Col ι) (i : ℤ) : (c.wall i).col.Parallel c :=
  (Col.wall_eq_wall.mp (wall_col (c.wall i))).imp And.left And.left

theorem exists_wall_eq {w : Wall ι} {c : Col ι} (h : w.col.Parallel c) :
    ∃ j, c.wall j = w := by
  rcases h.symm with rfl | rfl
  · exact ⟨_, wall_col w⟩
  · exact ⟨-w.label, by simp⟩

/-- Descend a function on labelled columns. -/
def lift {α : Sort*} (f : Col ι → ℤ → α) (h : ∀ c i, f (-c) (-i) = f c i) : Wall ι → α :=
  Quotient.lift (fun x => f x.1 x.2) (by
    rintro a b (rfl | rfl)
    · rfl
    · exact h b.1 b.2)

@[simp]
theorem lift_wall {α : Sort*} (f : Col ι → ℤ → α) (h : ∀ c i, f (-c) (-i) = f c i)
    (c : Col ι) (i : ℤ) : lift f h (c.wall i) = f c i := rfl

instance [Countable ι] : Countable (Wall ι) :=
  show Countable (Quotient (Col.wallSetoid ι)) from Quotient.out_injective.countable

/-- Zero extension of a wall. -/
def pad (w : Wall ι) (e : ι ↪ κ) : Wall κ :=
  lift (fun c i => (c.pad e).wall i) (by simp [Col.pad_neg]) w

theorem pad_wall (c : Col ι) (i : ℤ) (e : ι ↪ κ) :
    (c.wall i).pad e = (c.pad e).wall i := rfl

theorem pad_injective (e : ι ↪ κ) : Injective (fun w => pad w e) := by
  intro w v
  cases w
  cases v
  simp [pad_wall, Col.wall_eq_wall, ← Col.pad_neg]

@[simp] theorem pad_inj (e : ι ↪ κ) {w v : Wall ι} : w.pad e = v.pad e ↔ w = v :=
  (pad_injective e).eq_iff

/-- Zero-extension embedding. -/
def padEmb (e : ι ↪ κ) : Wall ι ↪ Wall κ :=
  ⟨_, pad_injective e⟩

@[simp] theorem padEmb_apply (e : ι ↪ κ) (w : Wall ι) : padEmb e w = w.pad e := rfl

theorem col_pad_parallel (w : Wall ι) (e : ι ↪ κ) :
    (w.pad e).col.Parallel (w.col.pad e) := by
  have h : w.pad e = (w.col.pad e).wall w.label := by rw [← pad_wall, wall_col]
  rw [h]
  exact col_parallel ..

@[simp] theorem pad_refl (w : Wall ι) : w.pad (.refl _) = w := by
  cases w
  simp [pad_wall]

theorem pad_pad (w : Wall ι) (e : ι ↪ κ) (f : κ ↪ σ) :
    (w.pad e).pad f = w.pad (e.trans f) := by
  cases w
  simp [pad_wall, Col.pad_pad]

/-- Support of a wall. -/
def support (w : Wall ι) : Finset ι := w.col.support

@[simp] theorem support_col (w : Wall ι) : w.col.support = w.support := rfl

@[simp] theorem support_wall (c : Col ι) (i : ℤ) :
    (c.wall i).support = c.support :=
  (col_parallel c i).congr _ Col.support_neg

@[simp] theorem support_pad (w : Wall ι) (e : ι ↪ κ) :
    (w.pad e).support = w.support.map e := by
  cases w
  simp [pad_wall]

theorem mem_range_pad (e : ι ↪ κ) (w : Wall κ) :
    w ∈ Set.range (fun v => pad v e) ↔ (w.support : Set κ) ⊆ Set.range e := by
  constructor
  · rintro ⟨v, rfl⟩ j hj
    change j ∈ (v.pad e).support at hj
    rw [support_pad, Finset.mem_map] at hj
    exact ⟨hj.choose, hj.choose_spec.2⟩
  intro h
  obtain ⟨c, hc : c.pad e = w.col⟩ := (Col.mem_range_pad _ w.col).mpr h
  exact ⟨c.wall w.label, by simp [pad_wall, hc]⟩

/-- Distinct labels on parallel columns. -/
def Alt (w v : Wall ι) : Prop := w.col.Parallel v.col ∧ w ≠ v

@[symm] theorem Alt.symm {w v : Wall ι} (h : w.Alt v) : v.Alt w :=
  ⟨h.1.symm, h.2.symm⟩

@[simp] theorem not_alt_self (w : Wall ι) : ¬ w.Alt w := fun h => h.2 rfl

@[simp] theorem wall_alt_wall (c : Col ι) (i j : ℤ) :
    (c.wall i).Alt (c.wall j) ↔ i ≠ j := by
  simp [Alt, (col_parallel c i).trans (col_parallel c j).symm]

theorem exists_alt (w : Wall ι) : ∃ v, w.Alt v := by
  cases w with
  | _ c i => exact ⟨c.wall (i+1), (wall_alt_wall ..).2 (by omega)⟩

@[simp] theorem pad_alt_pad (w v : Wall ι) (e : ι ↪ κ) :
    (w.pad e).Alt (v.pad e) ↔ w.Alt v := by
  rw [Alt, Alt, Ne, pad_inj, ← Col.Parallel.pad_iff e (c := w.col) (d := v.col)]
  exact and_congr ⟨fun h => ((col_pad_parallel w e).symm.trans h).trans (col_pad_parallel v e),
    fun h => ((col_pad_parallel w e).trans h).trans (col_pad_parallel v e).symm⟩ Iff.rfl

end Wall

end OAI.NumberTheory.BSD
