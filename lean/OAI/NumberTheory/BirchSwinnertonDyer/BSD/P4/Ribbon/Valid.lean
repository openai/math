module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Buffer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WrdCtrl

/-! Ribbons in a coefficient model. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

variable (r : Ribbon) (C : Context)

/-- The ribbon is valid for this coefficient model. -/
abbrev Valid : Prop := r.Good C.R.ref C.model.axes

/-- Footprint. -/
abbrev axes : Set ℝ := r.live C.R.ref

/-- Allowed support. -/
abbrev spread : Set ℝ := C.model.spread (r.axes C)

/-- Unary margin. -/
def margin : ℝ := r.coeff.margin C.model.cost ()

/-- Threshold for degree of an additional root pole: high. -/
def ceil : ℝ := r.margin C + r.buffer - r.width r.star.root

/-- Threshold for degree of an additional root pole: low. -/
def floor : ℝ := -(r.margin C + r.buffer) - r.width r.star.root



lemma margin_nonneg : 0 ≤ r.margin C :=
  WW.margin_nonneg _ _ C.model.cost_nonneg

lemma floor_le_ceil : r.floor C ≤ r.ceil C :=
  sub_le_sub_right (neg_le_self (add_nonneg (r.margin_nonneg _) r.buffer_nonneg)) _

lemma margin_word_root : r.word.margin C.model.cost r.star.root = r.margin C :=
  WW.margin_reaxis _ _ () (f := fun _ => r.star.root) (fun _ _ _ => Subsingleton.elim ..)

lemma margin_word_ne {i} (h : i ≠ r.star.root) : r.word.margin C.model.cost i = 0 :=
  WW.margin_of_notMem _ _ _ (fun hi => h (r.axes_word hi))

@[simp] lemma margin_keep (s) : (r.keep s).margin C = r.margin C := rfl

@[simp] lemma margin_reset (v b) : (r.reset v b).margin C = r.margin C := rfl

lemma ceil_keep_le (s) : (r.keep s).ceil C ≤ r.ceil C := by
  unfold ceil
  rw [margin_keep, width_keep, root_keep]
  gcongr
  exact r.buffer_keep_le s

lemma floor_le_keep (s) : r.floor C ≤ (r.keep s).floor C := by
  unfold floor
  rw [margin_keep, width_keep, root_keep]
  gcongr
  exact r.buffer_keep_le s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
