module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import Mathlib.Algebra.Order.Positive.Field

/-!
# Scaling an arithmetic

All underlying categories are *definitionally* the same. There is a risk of
ambiguity and of accidental unification across scaled/unscaled contexts. The
definition is thus only semireducible.

Frame presentation (choice of representative) is not preserved by definition;
e.g., to identify windows we need isos.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) (c : {x : ℝ // 0 < x})

/-- Multiply degrees by `c`. -/
def scale : Arith :=
  { R with
    deg := fun X => c * R.deg X
    deg_exact := fun _ _ _ _ _ h => by rw [R.deg_exact h, mul_add]
    deg_pos' := fun X h hn => mul_pos c.2 (R.deg_pos' X h hn)
    deg_tensor' := fun A X h => by
      rw [R.deg_tensor' A X h, mul_add, mul_left_comm, ← mul_assoc (c : ℝ)] }

variable {R}

/-- Same bundle in scaled arithmetic. -/
def Bundle.scale (A : R.Bundle) (c : {x : ℝ // 0 < x}) : (R.scale c).Bundle :=
  ⟨A.obj, A.gen, A.iso, ⟨A.isBundle.detectInto⟩⟩

variable {c}

def Bundle.unscale (A : (R.scale c).Bundle) : R.Bundle :=
  ⟨A.obj, A.gen, A.iso, ⟨A.isBundle.detectInto⟩⟩

def Form.scale {P : R.G} (L : Form P) (c : {x : ℝ // 0 < x}) :
    Form (R := R.scale c) P :=
  { accepts := fun A => L.accepts A.unscale
    represented := by
      obtain ⟨X, h⟩ := L.represented
      exact ⟨⟨X.obj, X.iso, ⟨X.isBundle.detectInto⟩⟩, by rw [h]; rfl⟩ }

def Form.unscale {P : (R.scale c).G} (L : Form P) : Form (R := R) P :=
  { accepts := fun A => L.accepts (A.scale c)
    represented := by
      obtain ⟨X, h⟩ := L.represented
      exact ⟨⟨X.obj, X.iso, ⟨X.isBundle.detectInto⟩⟩, by rw [h]; rfl⟩ }

@[simp] theorem Bundle.scale_unscale (A : (R.scale c).Bundle) : A.unscale.scale c = A := rfl

@[simp] theorem Form.scale_unscale {P : (R.scale c).G} (L : Form P) : L.unscale.scale c = L :=
  rfl

variable (c)

@[simp] theorem Bundle.unscale_scale (A : R.Bundle) : (A.scale c).unscale = A := rfl

@[simp] theorem Form.unscale_scale {P : R.G} (L : Form P) : (L.scale c).unscale = L := rfl

theorem Bundle.form_scale (A : R.Bundle) : (A.scale c).form = A.form.scale c := rfl

@[simp] theorem Bundle.scale_deg (A : R.Bundle) : (A.scale c).deg = c * A.deg := rfl

@[simp] theorem Bundle.scale_rank (A : R.Bundle) : (A.scale c).rank = A.rank := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
theorem Form.scale_le_scale {P : R.G} (L M : Form P) :
    L.scale c ≤ M.scale c ↔ L ≤ M :=
  ⟨fun h A => h (A.scale c), fun h A => h A.unscale⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
