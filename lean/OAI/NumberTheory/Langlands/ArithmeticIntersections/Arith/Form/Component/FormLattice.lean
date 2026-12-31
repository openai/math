module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormComponent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormUpper
public import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithFormBounds
import Mathlib.Order.Bounds.Image

/-!
# Ranked lattice component
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component

open scoped Ac

variable {R : Arith} {P : R.G} {L : Form P} (X Y : L.Component)

theorem isGLB_val_inf : IsGLB {X.val, Y.val} (min X Y).val := by
  obtain ⟨I, h⟩ := exists_glb_of_edist_lt (X.edist_val_lt Y)
  let Z : L.Component := ⟨I, lt_of_le_of_lt (edist_triangle _ X.val _)
    (ENNReal.add_lt_top.mpr ⟨edist_lt_of_le (h.1 (by simp)), X.finite⟩)⟩
  have hz : IsGLB {X, Y} Z := by
    exact IsGLB.of_image val_le_val (by simpa [Set.image_insert_eq] using! h)
  have hex : ∃ Z, IsGLB {X, Y} Z := ⟨Z, hz⟩
  have e : min X Y = Z := by
    unfold min instMin
    exact (dite_eq_left hex).trans (hex.choose_spec.unique hz)
  rw [e]
  exact h

theorem isLUB_val_sup : IsLUB {X.val, Y.val} (max X Y).val := by
  obtain ⟨I, h⟩ := exists_lub_of_edist_lt (X.edist_val_lt Y)
  let Z : L.Component := ⟨I, lt_of_le_of_lt (edist_triangle _ X.val _)
    (ENNReal.add_lt_top.mpr ⟨(edist_comm ..).trans_lt (edist_lt_of_le (h.1 (by simp))), X.finite⟩)⟩
  have hz : IsLUB {X, Y} Z := by
    exact IsLUB.of_image val_le_val (by simpa [Set.image_insert_eq] using! h)
  have hex : ∃ Z, IsLUB {X, Y} Z := ⟨Z, hz⟩
  have e : max X Y = Z := by
    unfold max instMax
    exact (dite_eq_left hex).trans (hex.choose_spec.unique hz)
  rw [e]
  exact h

instance : Lattice L.Component where
  inf := min
  sup := max
  inf_le_left X Y := (X.isGLB_val_inf Y).1 (by simp)
  inf_le_right X Y := (X.isGLB_val_inf Y).1 (by simp)
  le_inf A X Y hx hy := (X.isGLB_val_inf Y).2 (by simp [lowerBounds, hx, hy])
  le_sup_left X Y := (X.isLUB_val_sup Y).1 (by simp)
  le_sup_right X Y := (X.isLUB_val_sup Y).1 (by simp)
  sup_le X Y A hx hy := (X.isLUB_val_sup Y).2 (by simp [upperBounds, hx, hy])

theorem deg_sup_add_deg_inf : (X ⊔ Y).deg + (X ⊓ Y).deg = X.deg + Y.deg :=
  deg_lub_add_deg_glb (X.isLUB_val_sup Y) (X.isGLB_val_inf Y)

instance : Ranked L.Component where
  rk := deg
  rk_strictMono := fun _ _ h => deg_strictMono h
  rk_sup_add_rk_inf := deg_sup_add_deg_inf

theorem rk_eq : Ranked.rk X = X.deg := rfl

theorem gap_eq :
    gap X Y = (X.val.pole Y.val (aid P)).toReal :=
  (domain_aid_iff.mpr (X.isGLB_val_inf Y)).pole_toReal.symm

instance : RankMetric L.Component where
  dist_eq_rdist X Y := by
    rw [dist_edist, ← X.edist_val Y, edist_eq, rdist, gap_eq, gap_eq]
    exact ENNReal.toReal_add (edist_lt_top.mp (X.edist_val_lt Y)).ne
      (edist_lt_top.mp (Y.edist_val_lt X)).ne

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component
