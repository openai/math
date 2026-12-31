module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite-distance components of form space

The component is an ordinary metric space with a partial order. The inf/sup
operations are defined here. See also lattice instance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} {P : R.G}

/-- Metric component of forms at finite distance from form L. -/
@[ext] structure Form.Component (L : Form P) where
  val : Form P
  finite : edist val L < ⊤

/-- Metric component of forms at finite distance from bundle A. -/
abbrev Bundle.Chart (A : R.Bundle) := A.form.Component

namespace Form

def base (L : Form P) : L.Component := ⟨L, by simp⟩

namespace Component

variable {L : Form P}

instance : CoeOut L.Component (Form P) := ⟨val⟩

theorem val_injective : Function.Injective (val (L := L)) := fun _ _ => Component.ext

@[simp] theorem val_inj {X Y : L.Component} : X.val = Y.val ↔ X = Y := val_injective.eq_iff

@[simp] theorem val_base (L : Form P) : L.base.val = L := rfl

instance : Inhabited L.Component := ⟨L.base⟩

instance : PartialOrder L.Component := .lift val val_injective

@[simp] theorem val_le_val {X Y : L.Component} : X.val ≤ Y.val ↔ X ≤ Y := Iff.rfl

theorem edist_val_lt (X Y : L.Component) : edist X.val Y.val < ⊤ :=
  lt_of_le_of_lt (edist_triangle_right _ _ L) (ENNReal.add_lt_top.mpr ⟨X.finite, Y.finite⟩)

instance : MetricSpace L.Component :=
  letI := EMetricSpace.induced (val (L := L)) val_injective inferInstance
  EMetricSpace.toMetricSpace fun X Y => (edist_val_lt X Y).ne

@[simp] theorem edist_val (X Y : L.Component) : edist X.val Y.val = edist X Y := rfl

open Classical in
instance : Min L.Component :=
  ⟨fun X Y => if h : ∃ Z, IsGLB {X, Y} Z then h.choose else X⟩

open Classical in
instance : Max L.Component :=
  ⟨fun X Y => if h : ∃ Z, IsLUB {X, Y} Z then h.choose else X⟩

def deg (X : L.Component) := X.val.deg

end Component
end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
