module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Lens
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth

/-!
# Base rectangle and display scales

A `Backdrop C` consists of a rectangular base on the axes of the model
together with scales (one for each axis). Geometric input to arithmetic
residue operations. All base widths are nonnegative.

* **Physical** operations ignore scales (except that costs of
  presentations/gauges may depend on them).
  The scale at the root is used as the scale for a ribbon.
* **Displayed** operations, such as complete raw frames, also use
  scales to transform heights, times, pole caps and depths.
* For stability one uses a `Standard` placement (displayed
  widths `b₀`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

@[ext]
structure Backdrop (C : Context) extends Lens where
  box : C.R.Rect
  axes : box.live ⊆ C.model.axes
  nonneg : ∀ i, 0 ≤ (box i).width

namespace Backdrop
open P2

variable {C : Context} (D : Backdrop C)

abbrev base : ℝ → Pole := D.box

abbrev width (i : ℝ) : ℝ := (D.base i).width

abbrev live : Set ℝ := D.box.live

/-- The standard display condition for unmarked raw frames. -/
def Standard : Prop :=
  ∀ i, D.width i = D.factor i * b₀

variable {D}

theorem Standard.width_pos (h : D.Standard) (i : ℝ) : 0 < D.width i := by
  rw [h i]
  exact mul_pos (D.pos i) b₀_pos

theorem Standard.factor (h : D.Standard) (i : ℝ) :
    D.factor i = D.width i / b₀ :=
  (eq_div_iff b₀_pos.ne').mpr (h i).symm


/-- Choose scales giving standard geometry. -/
def standard (C : Context) (B : C.R.Rect) (live : B.live ⊆ C.model.axes)
    (pos : ∀ i, 0 < (B i).width) : Backdrop C where
  toLens := Lens.of (fun i ↦ (B i).width / b₀) (fun i ↦ div_pos (pos i) b₀_pos)
  box := B
  axes := live
  nonneg i := (pos i).le

theorem standard_isStandard (C : Context) (B live pos) :
    (standard C B live pos).Standard :=
  fun _ ↦ (div_mul_cancel₀ _ b₀_pos.ne').symm

theorem width_ref (C : Context) : C.R.ref.width = C.R.b := by
  simp [Realization.ref]

/-- The nominal placement, scale factors 1. Every geometric input in
display units is interpreted literally. -/
@[instance_reducible]
def nominal (C : Context) : Backdrop C where
  toLens := Lens.nominal
  box := Box.base
  axes := by simp
  nonneg _ := (width_ref C).symm ▸ C.R.b_pos.le

@[simp] theorem nominal_live (C : Context) : (nominal C).live = ∅ :=
  Box.live_base

@[simp] theorem nominal_width (C : Context) (i) : (nominal C).width i = C.R.b :=
  width_ref C

theorem nominal_standard (h : C.R.b = b₀) : (nominal C).Standard :=
  fun i ↦ (nominal_width C i).trans (h.trans (one_mul _).symm)

theorem nominal_standard_basin (B : Basin) :
    (nominal B.toContext).Standard :=
  nominal_standard B.width

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
