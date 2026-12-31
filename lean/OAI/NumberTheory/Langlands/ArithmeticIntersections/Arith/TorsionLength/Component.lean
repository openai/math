module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength.Delta
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.Component.FormLattice

/-!
# Relative degrees on a form component
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength

open scoped Ac

variable {R : Arith} (ℓ : TorsionLength R)
  {P : R.G} {L : Form P} (X Y : L.Component)

@[simp] theorem deg_base : ℓ.deg L.base = 0 := ℓ.delta_self L

theorem deg_sub :
    ℓ.deg X - ℓ.deg Y = ℓ.delta X.val Y.val :=
  sub_eq_iff_eq_add.mpr (ℓ.delta_add (X.edist_val_lt Y) Y.finite)

theorem deg_mono {X Y : L.Component} (h : X ≤ Y) :
    ℓ.deg X ≤ ℓ.deg Y := by
  rw [← sub_nonneg, deg_sub]
  exact ℓ.delta_nonneg h

theorem pole_aid_val_lt : ℓ.pole X.val Y.val (aid P) < ⊤ :=
  ℓ.pole_lt_top.mpr (Form.edist_lt_top.mp (X.edist_val_lt Y))

theorem pole_aid_sup :
    (ℓ.pole X.val Y.val (aid P)).toReal = ℓ.deg (X ⊔ Y) - ℓ.deg Y := by
  rw [deg_sub]; exact ℓ.pole_lub (X.isLUB_val_sup Y)

theorem pole_aid_inf :
    (ℓ.pole X.val Y.val (aid P)).toReal = ℓ.deg X - ℓ.deg (X ⊓ Y) := by
  rw [deg_sub]; exact ℓ.pole_glb (X.isGLB_val_inf Y)

theorem deg_sup_add_deg_inf :
    ℓ.deg (X ⊔ Y) + ℓ.deg (X ⊓ Y) = ℓ.deg X + ℓ.deg Y :=
  sub_eq_sub_iff_add_eq_add.mp ((ℓ.pole_aid_sup X Y).symm.trans (ℓ.pole_aid_inf X Y))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionLength
