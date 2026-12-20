module

public import OAI.NumberTheory.BSD.AG.Widths.Axis

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C07

/-- Vertical marker designation with frozen widths `a` for extras.
`a` values in the image of `e` are immaterial. -/
@[ext] structure View (κ : Type) (Y : Scope) where
  e : Y ↪ κ
  a : κ → ℚ

variable {κ : Type} {Y U : Scope} {col : Color}

namespace View

variable (v : View κ Y)

/-- Marker designation valid with given color. -/
structure Valid (col : Color) : Prop where
  uni : Uniform Y col
  pos : ∀ i ∉ Set.range v.e, 0 < v.a i

/-- Extend pencil widths to all vertical axes. -/
def fill (d : Y → ℚ) : κ → ℚ := Function.extend v.e d v.a

@[simp]
theorem fill_e (d : Y → ℚ) (y : Y) : v.fill d (v.e y) = d y :=
  v.e.injective.extend_apply ..

theorem fill_out (d : Y → ℚ) {i : κ} (h : i ∉ Set.range v.e) :
    v.fill d i = v.a i :=
  Function.extend_apply' d v.a i h

theorem eq_fill {d : Y → ℚ} {a : κ → ℚ}
    (h : ∀ y : Y, a (v.e y) = d y)
    (h' : ∀ i ∉ Set.range v.e, a i = v.a i) :
    a = v.fill d := by
  funext i
  by_cases hi : i ∈ Set.range v.e
  · obtain ⟨y, rfl⟩ := hi
    rw [fill_e, h]
  · rw [fill_out _ _ hi, h' _ hi]

theorem Valid.fill_pos {v : View κ Y} (hv : v.Valid col)
    {d : Y → ℚ} (hd : ∀ y, 0 < d y) (i : κ) : 0 < v.fill d i := by
  by_cases hi : i ∈ Set.range v.e
  · obtain ⟨y, rfl⟩ := hi
    rw [fill_e]; exact hd y
  rw [fill_out _ _ hi]
  exact hv.pos i hi

@[simp] theorem fill_self : v.fill (fun y => v.a (v.e y)) = v.a :=
  (v.eq_fill (fun _ => rfl) (fun _ _ => rfl)).symm

theorem fill_update [DecidableEq κ] (d : Y → ℚ) (y : Y) (q : ℚ) :
    v.fill (Function.update d y q) = Function.update (v.fill d) (v.e y) q := by
  refine (v.eq_fill (fun y' => ?_) (fun i hi => ?_)).symm
  · simp [Function.update_apply]
  · have : i ≠ v.e y := fun h => hi ⟨y, h.symm⟩
    simp [this, fill_out _ _ hi]

/-- One-axis view. -/
def one (y : Axis) (i : κ) (a : κ → ℚ) : View κ {y} where
  e := ⟨fun _ => i, fun {_ _} _ => Subsingleton.elim _ _⟩
  a := a

section
variable {y : Axis} {i : κ} {a : κ → ℚ}

theorem valid_one (hy : y.color = col) (hd : y.div = true)
    (ha : ∀ j ≠ i, 0 < a j) :
    (one y i a).Valid col := by
  constructor
  · simp [Uniform, AllDiv, hy, hd]
  · intro j hj
    exact ha _ (fun h => hj ⟨⟨y, by simp⟩, h.symm⟩)

@[simp]
theorem one_e (z : ({y} : Scope)) : (one y i a).e z = i := rfl

theorem fill_one [DecidableEq κ] (d : ({y} : Scope) → ℚ) :
    (one y i a).fill d = Function.update a i (d ⟨y, by simp⟩) := by
  refine (eq_fill _ (fun z => ?_) (fun j hj => ?_)).symm
  · rw [one_e, Function.update_self]
    exact congrArg d (Subsingleton.elim _ _)
  · have h : j ≠ i := fun h => hj ⟨⟨y, by simp⟩, h.symm⟩
    exact Function.update_of_ne h ..
end

/-- Use every axis. -/
def all (e : Y ≃ κ) : View κ Y :=
  ⟨e.toEmbedding, fun _ => 1⟩

theorem valid_all (e : Y ≃ κ) (hu : Uniform Y col) :
    (all e).Valid col :=
  ⟨hu, fun _ _ => zero_lt_one⟩

@[simp] theorem all_e (e : Y ≃ κ) : (all e).e = e.toEmbedding := rfl

theorem fill_all (e : Y ≃ κ) (d : Y → ℚ) :
    (all e).fill d = d ∘ e.symm := by
  funext i
  obtain ⟨y, rfl⟩ := e.surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  exact fill_e (all e) d y

/-- Further freeze axes. -/
def sub (w : View Y U) : View κ U :=
  ⟨w.e.trans v.e, v.fill w.a⟩

section
variable {v : View κ Y} {w : View Y U}

@[simp] theorem sub_e : (v.sub w).e = w.e.trans v.e := rfl

theorem Valid.sub (hv : v.Valid col) (hw : w.Valid col) :
    (v.sub w).Valid col := by
  refine ⟨hw.uni, fun i hi => ?_⟩
  change 0 < v.fill w.a i
  by_cases h : i ∈ Set.range v.e
  · obtain ⟨y, rfl⟩ := h
    rw [fill_e]
    refine hw.pos y ?_
    rintro ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  · rw [fill_out _ _ h]
    exact hv.pos _ h
end

theorem fill_sub (w : View Y U) (d : U → ℚ) :
    (v.sub w).fill d = v.fill (w.fill d) := by
  refine (eq_fill _ (fun y => ?_) (fun i hi => ?_)).symm
  · simp
  · change _ = v.fill w.a i
    by_cases h : i ∈ Set.range v.e
    · obtain ⟨y, rfl⟩ := h
      rw [fill_e, fill_e]
      apply w.fill_out
      rintro ⟨z, rfl⟩
      exact hi ⟨z, rfl⟩
    · rw [fill_out _ _ h, fill_out _ _ h]

end View
end OAI.NumberTheory.BSD.C07
