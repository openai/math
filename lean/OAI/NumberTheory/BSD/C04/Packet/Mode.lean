module
public import OAI.NumberTheory.BSD.C04.Column
public import OAI.NumberTheory.BSD.C04.Wall.Defs
import OAI.NumberTheory.BSD.Cat.Arrow.Rank

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage

namespace OAI.NumberTheory.BSD

variable {ι κ α : Type*}

theorem Col.isDiag_sq {v : Col ι} : (v.sq ℚ).IsDiag ↔ v.IsAxis := by
  refine ⟨fun h => ?_, fun h => h.sq⟩
  obtain ⟨i, hi⟩ := v.exists_ne_zero
  have hv (j) (hj : j ≠ i) : v j = 0 := by
    have hd : v.sq ℚ j i = 0 := h hj
    simpa [sq_apply, hi] using hd
  have hu : IsUnit (v i) := Ideal.span_singleton_eq_top.mp (v.prim_le _ (fun j => by
    by_cases hj : j = i
    · subst j; exact Ideal.subset_span rfl
    · rw [hv j hj]
      exact Ideal.zero_mem _))
  refine ⟨⟨i, hu.unit⟩, ?_⟩
  classical
  ext j
  by_cases hj : j = i <;> simp [SignedAxis.col_apply, hj, hv]

/-- Full system or axial system. -/
inductive PktMode
  | full
  | axial
  deriving DecidableEq

namespace PktMode

variable (m : PktMode)

/-- Width considered. -/
def Width (A : Herm ι ℚ) : Prop :=
  match m with | .full => True | .axial => A.IsDiag

/-- Width considered, positive definite. -/
structure PD (A : Herm ι ℚ) : Prop where
  width : m.Width A
  pd : A.PD

/-- Ray for walls. -/
def Ray (v : Col ι) : Prop :=
  match m with | .full => True | .axial => v.IsAxis

/-- Allowed column for packets. -/
def Column (v : Col ι) : Prop :=
  match m with | .full => v.Allowed | .axial => v.IsAxis

variable {A B : Herm ι ℚ} {v : Col ι}

@[simp] theorem width_full : full.Width A := trivial
@[simp] theorem ray_full : full.Ray v := trivial
@[simp] theorem column_full : full.Column v ↔ v.Allowed := Iff.rfl
@[simp] theorem width_axial : axial.Width A ↔ A.IsDiag := Iff.rfl
@[simp] theorem ray_axial : axial.Ray v ↔ v.IsAxis := Iff.rfl
@[simp] theorem column_axial : axial.Column v ↔ v.IsAxis := Iff.rfl

@[simp] theorem pd_full : full.PD A ↔ A.PD :=
  ⟨PD.pd, fun h => ⟨width_full, h⟩⟩

theorem pd_axial : axial.PD A ↔ A.IsDiag ∧ A.PD :=
  ⟨fun h => ⟨h.width, h.pd⟩, fun h => ⟨h.1, h.2⟩⟩

theorem width (h : A.IsDiag) : m.Width A := by cases m <;> simp_all

theorem pd (h : A.IsDiag) (h' : A.PD) : m.PD A := ⟨m.width h, h'⟩

theorem column (h : v.IsAxis) : m.Column v := by cases m <;> simp [h, h.allowed]

theorem ray (h : v.IsAxis) : m.Ray v := by cases m <;> simp_all

@[simp] theorem width_zero : m.Width (0 : Herm ι ℚ) := m.width Herm.isDiag_zero

@[simp] theorem width_one : m.Width (1 : Herm ι ℚ) := m.width Herm.isDiag_one

@[simp] theorem width_diag (d : ι → ℚ) : m.Width (.diag d) := m.width (Herm.isDiag_diag d)

@[simp] theorem width_neg : m.Width (-A) ↔ m.Width A := by
  cases m
  · simp
  · simp only [width_axial]
    exact ⟨fun h => by simpa using h.neg, Herm.IsDiag.neg⟩

@[simp] theorem width_pad (e : ι ↪ κ) : m.Width (A.pad e) ↔ m.Width A := by cases m <;> simp

@[simp] theorem width_block {C : Herm κ ℚ} :
    m.Width (A.block C) ↔ m.Width A ∧ m.Width C := by cases m <;> simp

@[simp] theorem width_sq : m.Width (v.sq ℚ) ↔ m.Ray v := by cases m <;> simp [Col.isDiag_sq]

theorem width_wall_sq (a : Wall ι) : m.Width (a.sq ℚ) ↔ m.Ray a.col := by
  simpa using (m.width_sq (v := a.col))

@[simp] theorem column_axis (i : ι) : m.Column (.axis i) := m.column (Col.isAxis_axis i)

@[simp] theorem column_signed (i : SignedAxis ι) : m.Column i.col := m.column i.isAxis_col

@[simp] theorem ray_axis (i : ι) : m.Ray (.axis i) := m.ray (Col.isAxis_axis i)

@[simp] theorem ray_signed (i : SignedAxis ι) : m.Ray i.col := m.ray i.isAxis_col

@[simp] theorem column_neg : m.Column (-v) ↔ m.Column v := by cases m <;> simp
@[simp] theorem ray_neg : m.Ray (-v) ↔ m.Ray v := by cases m <;> simp

@[simp] theorem column_pad (e : ι ↪ κ) : m.Column (v.pad e) ↔ m.Column v := by cases m <;> simp
@[simp] theorem ray_pad (e : ι ↪ κ) : m.Ray (v.pad e) ↔ m.Ray v := by cases m <;> simp

@[simp] theorem ray_wall (n : ℤ) : m.Ray (v.wall n).col ↔ m.Ray v := by
  rcases Wall.col_parallel v n with h|h <;> simp [h]

@[simp] theorem ray_wall_pad (e : ι ↪ κ) (a : Wall ι) :
    m.Ray (a.pad e).col ↔ m.Ray a.col := by
  cases a
  simp [Wall.pad_wall]

variable {m}

theorem Column.allowed (h : m.Column v) : v.Allowed := by
  cases m
  · exact h
  · exact (column_axial.mp h).allowed

theorem Column.ray (h : m.Column v) : m.Ray v := by cases m <;> simp_all

theorem Column.neg (h : m.Column v) : m.Column (-v) := (m.column_neg).mpr h
theorem Ray.neg (h : m.Ray v) : m.Ray (-v) := (m.ray_neg).mpr h
theorem Ray.sq (h : m.Ray v) : m.Width (v.sq ℚ) := (m.width_sq).mpr h

theorem Ray.wall_sq {a : Wall ι} (h : m.Ray a.col) : m.Width (a.sq ℚ) :=
  (m.width_wall_sq _).mpr h

theorem Width.neg (h : m.Width A) : m.Width (-A) := (m.width_neg).mpr h

theorem Width.add (h : m.Width A) (k : m.Width B) : m.Width (A+B) := by
  cases m
  · trivial
  · exact Herm.IsDiag.add h k

theorem Width.sub (h : m.Width A) (k : m.Width B) : m.Width (A-B) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Width.smul (h : m.Width A) (s : ℚ) : m.Width (s • A) := by
  cases m
  · trivial
  · exact Herm.IsDiag.smul s h

theorem width_smul {s : ℚ} (hs : s ≠ 0) : m.Width (s • A) ↔ m.Width A :=
  ⟨fun h => by simpa [hs] using h.smul s⁻¹, fun h => h.smul _⟩

/-- Allowed grid and its width. -/
structure Frame (m : PktMode) (A : Herm ι ℚ) (v : α → Col ι) : Prop where
  pd : m.PD A
  valid : ValidFrame A v
  column (i : α) : m.Column (v i)

namespace Frame

theorem full (h : A.PD) {v : α → Col ι} (hv : ValidFrame A v) : PktMode.full.Frame A v :=
  ⟨pd_full.mpr h, hv, hv.allowed⟩

theorem single [Subsingleton α] (h : m.PD A) (hv : m.Column v) :
    m.Frame A (fun _ : α => v) :=
  ⟨h, .single hv.allowed, fun _ => hv⟩

theorem signed (m : PktMode) (hd : A.IsDiag) (hp : A.PD)
    (i : α → SignedAxis ι) (hi : Function.Injective (fun j => (i j).idx)) :
    m.Frame A (fun j => (i j).col) :=
  ⟨m.pd hd hp, .signed hd i hi, fun _ => m.column_signed _⟩

theorem axes (m : PktMode) (hd : A.IsDiag) (hp : A.PD) (i : α ↪ ι) :
    m.Frame A (fun j => Col.axis (i j)) :=
  ⟨m.pd hd hp, .axes hd i, fun _ => m.column_axis _⟩

theorem comp {v : α → Col ι} (h : m.Frame A v)
    {f : κ → α} (hf : Function.Injective f) :
    m.Frame A (fun i => v (f i)) :=
  ⟨h.pd, h.valid.comp hf, fun _ => h.column _⟩

end Frame

section
variable [Finite ι]

open Classical in
/-- Determinant on permitted widths, else zero. -/
def delta (m : PktMode) (A : Herm ι ℚ) : ℚ :=
  if m.Width A then A.delta else 0

theorem Width.delta (h : m.Width A) : m.delta A = A.delta := ite_eq_left h

theorem delta_non_width (h : ¬m.Width A) : m.delta A = 0 := ite_eq_right h

theorem PD.delta (h : m.PD A) : m.delta A = A.det :=
  h.width.delta.trans h.pd.delta

theorem delta_non_pd (h : ¬m.PD A) : m.delta A = 0 := by
  by_cases hw : m.Width A
  · exact hw.delta.trans (Herm.delta_of_not fun hp => h ⟨hw, hp⟩)
  · exact delta_non_width hw

@[simp] theorem delta_full : full.delta A = A.delta := width_full.delta

end

section
variable [Finite ι] {C : Stage} {W : Herm ι ℚ → C.Obj}

/-- Length and cover; ordinary wall system conditions in full mode,
their axial counterpart in axial mode. -/
structure WallOK (m : PktMode) (D : WallAct WallPos.weight W) (c : ℝ) : Prop where
  vol (A : Herm ι ℚ) : (W A).vol = c * (m.delta A : ℝ)
  cover {a b : Wall ι} (ha : m.Ray a.col) (hab : a.Alt b) (A : Herm ι ℚ) : D.CoverAt a b A

namespace WallOK
variable {D : WallAct WallPos.weight W} {c : ℝ}

theorem cover_full (h : full.WallOK D c) : D.Cover :=
  fun _ _ hab => h.cover ray_full hab

/-- Wall system view. -/
def sys (h : full.WallOK D c) : WallSys ι ℚ C c where
  obj := W
  D := D
  vol A := by simpa using h.vol A
  cover := h.cover_full

theorem of_sys (X : WallSys ι ℚ C c) : full.WallOK X.D c where
  vol A := by simpa using X.vol A
  cover _ hab := X.cover hab

theorem vol_zero (h : m.WallOK D c) (hA : ¬m.PD A) : (W A).vol = 0 := by
  simp [h.vol, delta_non_pd hA]

theorem vol_delta (h : m.WallOK D c) (hA : m.Width A) :
    (W A).vol = c * (A.delta : ℝ) := by rw [h.vol, hA.delta]

end WallOK
end

/-- Active wall operation, i.e. all support on rays of this mode. -/
def Active (m : PktMode) (p : WallPos ι ℚ) : Prop :=
  ∀ ⦃a : Wall ι⦄, p.val a ≠ 0 → m.Ray a.col

section
variable (m) (p q : WallPos ι ℚ)

@[simp] theorem active_full : full.Active p := fun _ _ => ray_full

@[simp] theorem active_zero : m.Active (0 : WallPos ι ℚ) := fun _ h => (h rfl).elim

@[simp] theorem active_add : m.Active (p+q) ↔ m.Active p ∧ m.Active q := by
  have hz (a : Wall ι) : (p+q).val a ≠ 0 ↔ p.val a ≠ 0 ∨ q.val a ≠ 0 := by
    rw [← not_and_or]
    exact not_congr (add_eq_zero_iff_of_nonneg (p.property a) (q.property a))
  simp only [Active, hz, or_imp, forall_and]

theorem active_single (a : Wall ι) (s : Thick ℚ) :
    m.Active (WallPos.single a s) ↔ m.Ray a.col ∨ s = 0 := by
  classical
  constructor
  · intro h
    by_cases hs : s.val = 0
    · exact .inr (Subtype.ext hs)
    · exact .inl (h (by simpa using hs))
  · rintro (ha|rfl)
    · intro b hb
      by_cases e : a = b
      · exact e ▸ ha
      · simp [e] at hb
    · simp

@[simp] theorem active_pad (e : ι ↪ κ) :
    m.Active (WallPos.pad e p) ↔ m.Active p := by
  induction p using WallPos.induction with
  | zero => simp
  | single => simp [active_single]
  | add p q hp hq => simp [hp, hq]

variable {m p q}

theorem Active.add (hp : m.Active p) (hq : m.Active q) : m.Active (p+q) :=
  (m.active_add ..).mpr ⟨hp, hq⟩

theorem Ray.active {a : Wall ι} (h : m.Ray a.col) (s : Thick ℚ) :
    m.Active (WallPos.single a s) :=
  (m.active_single ..).mpr (.inl h)

@[elab_as_elim] theorem Active.induction {P : WallPos ι ℚ → Prop}
    (hp : m.Active p) (zero : P 0)
    (single : ∀ a : Wall ι, m.Ray a.col → ∀ s, P (WallPos.single a s))
    (add : ∀ p q, m.Active p → m.Active q → P p → P q → P (p+q)) : P p := by
  induction p using WallPos.induction with
  | zero => exact zero
  | single a s =>
    rcases (m.active_single ..).mp hp with h|rfl
    · exact single _ h _
    · rw [map_zero]; exact zero
  | add p q h k =>
    obtain ⟨hp, hq⟩ := (m.active_add ..).mp hp
    exact add p q hp hq (h hp) (k hq)

theorem Active.weight (hp : m.Active p) : m.Width (WallPos.weight p) := by
  refine hp.induction (by simp) (fun a ha s => ?_) (fun _ _ _ _ h k => ?_)
  · rw [WallPos.weight_single]; exact ha.wall_sq.smul _
  · rw [map_add]; exact h.add k

end

namespace WallOK

open ShaFiniteness.Stage.Obj

variable [Finite ι] {C : Stage} [C.Strict] {W : Herm ι ℚ → C.Obj}
    {D : WallAct WallPos.weight W} {c : ℝ} (h : m.WallOK D c)

include h

theorem zero_from (hA : ¬m.PD A) {X : C.Obj} (f : W A ⟶ₒ X) : f = 0 :=
  Hom.rk_eq_zero.mp ((f.rk_le_src.trans (h.vol_zero hA).le).antisymm f.rk_nonneg)

theorem zero_to (hA : ¬m.PD A) {X : C.Obj} (f : X ⟶ₒ W A) : f = 0 :=
  Hom.rk_eq_zero.mp ((f.rk_le_tgt.trans (h.vol_zero hA).le).antisymm f.rk_nonneg)

theorem inactive {p : WallPos ι ℚ} (hp : ¬m.Active p) (A B : Herm ι ℚ) :
    (D p).run A B = 0 := by
  induction p using WallPos.induction generalizing A B with
  | zero => exact (hp m.active_zero).elim
  | single a s =>
    by_cases hA : m.PD A
    swap; · exact h.zero_from hA _
    by_cases hB : m.PD B
    swap; · exact h.zero_to hB _
    apply GOp.off
    rw [WallAct.deg, WallPos.weight_single]
    intro e
    apply hp
    apply (m.active_single ..).mpr
    by_cases hs : s.val = 0
    · exact .inr (Subtype.ext hs)
    · left
      rw [← width_wall_sq, ← width_smul hs]
      have := hB.width.sub hA.width
      rwa [← e, add_sub_cancel_left] at this
  | add p q ip iq =>
    rw [D.add, GOp.run_mul_right _ _ rfl]
    by_cases ha : m.Active p
    · rw [iq (fun hb => hp (ha.add hb))]
      simp
    · rw [ip ha]
      simp

end WallOK

end BSD.PktMode
