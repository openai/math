module

public import OAI.NumberTheory.Langlands.BlochKato.Surface.Divisor

/-! # Component inclusions of surface divisors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands

open Section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

variable (B : Surface G) (i : Bool)

/-- Pure relative divisor. -/
def rel : LHom (Age G) B.D where
  toFun f := B.make f 0
  map_add' _ _ := by apply B.extDiv <;> simp
  map_smul' _ _ := by apply B.extDiv <;> simp
  map_sup' _ _ := by apply B.extDiv <;> simp
  map_inf' _ _ := by apply B.extDiv <;> simp

@[simp] theorem age_rel (f) : B.age (B.rel f) = f := B.age_make ..
@[simp] theorem side_rel (f) : B.side i (B.rel f) = 0 := B.side_make ..

@[simp] theorem rel_nonneg {f} : 0 ≤ B.rel f ↔ 0 ≤ f := by simp [B.nonneg_iff]
@[simp] theorem deg_rel (f) : B.D.deg (B.rel f) = moment f := by ext; simp [deg_eq]

@[simp] theorem rel_mem_pr (f) : B.rel f ∈ B.D.pr ↔ B.score.Null f := by simp [B.mem_pr]

/-- Relative principal. -/
def relP : B.score.null →ₗ[ℝ] B.D.pr where
  toFun f := ⟨B.rel f, (B.rel_mem_pr _).mpr f.2⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

@[simp] theorem coe_relP (f) : (B.relP f : B.D) = B.rel f := rfl

/-- Divisor on one axis. Use `B.ax i` for the corresponding principal map. -/
def axis : LHom B.Axis B.D where
  toFun x := B.make 0 fun j => if j = i then x else 0
  map_add' _ _ := by
    apply B.extDiv
    · simp
    intro j
    by_cases h : j = i <;> simp [h]
  map_smul' _ _ := by
    apply B.extDiv
    · simp
    intro j
    by_cases h : j = i <;> simp [h]
  map_sup' _ _ := by
    apply B.extDiv
    · simp
    intro j
    by_cases h : j = i <;> simp [h]
  map_inf' _ _ := by
    apply B.extDiv
    · simp
    intro j
    by_cases h : j = i <;> simp [h]

@[simp] theorem age_axis (x) : B.age (B.axis i x) = 0 := B.age_make ..

theorem side_axis (j x) : B.side j (B.axis i x) = if j = i then x else 0 := B.side_make ..

@[simp] theorem side_axis_self (x) : B.side i (B.axis i x) = x := by simp [side_axis]

@[simp] theorem side_axis_ne {i j} (h : j ≠ i) (x) : B.side j (B.axis i x) = 0 := by
  simp [side_axis, h]

@[simp] theorem deg_axis (x) : B.D.deg (B.axis i x) = wp i (B.mass x) 0 := by
  funext j
  by_cases h : i = j <;> simp [deg_eq, wp, h]
  simp [Ne.symm h]

@[simp] theorem axis_nonneg_iff {x} : 0 ≤ B.axis i x ↔ 0 ≤ x := by
  refine ⟨fun h => ?_, (B.axis i).nonneg⟩
  simpa using (B.side i).nonneg h

@[simp] theorem axis_mem_pr (x) : B.axis i x ∈ B.D.pr := by simp [mem_pr]

/-- Divisor on one axis, considered as principal. -/
def ax : B.Axis →ₗ[ℝ] B.D.pr where
  toFun x := ⟨B.axis i x, B.axis_mem_pr ..⟩
  map_add' _ _ := Subtype.ext (map_add ..)
  map_smul' _ _ := Subtype.ext (map_smul ..)

@[simp] theorem coe_ax (x) : (B.ax i x : B.D) = B.axis i x := rfl

@[simp] theorem ax_nonneg {x} : 0 ≤ B.ax i x ↔ 0 ≤ x := B.axis_nonneg_iff i

theorem ax_mono : Monotone (B.ax i) := (B.axis i).monotone

theorem decomp (d : B.D) :
    B.rel (B.age d) + B.axis i (B.side i d) + B.axis (!i) (B.side (!i) d) = d := by
  apply B.extDiv
  · simp
  intro j
  cases i <;> cases j <;> simp

end OAI.NumberTheory.Langlands.BlochKato.Surface
