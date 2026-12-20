module

public import OAI.NumberTheory.BSD.C04.Wall.Marker
public import OAI.NumberTheory.BSD.C04.Herm.Pad
public import OAI.NumberTheory.BSD.C05.Mark.Basic

/-!
# Axis actions

The tuple of separate marker actions used after the rotation step.
Also available from a single multi-axis marker action, by restricting.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj
open scoped OAI.NumberTheory.BSD.GOp

namespace OAI.NumberTheory.BSD

namespace C07

variable {C : Stage} {κ : Type}

def axisEmb (i : κ) : Unit ↪ κ :=
  ⟨fun _ => i, fun {_ _} _ => Subsingleton.elim _ _⟩

@[simp] theorem axisEmb_apply (i : κ) (u : Unit) : axisEmb i u = i := rfl

abbrev axisInc (i : κ) : Herm Unit ℚ →+ Herm κ ℚ :=
  Herm.padAdd (axisEmb i)

/-- Marker action supported on the given axis. The action is still
on the original *full* width-indexed family. -/
abbrev AxisAction (M : MarkAlg) (X : Herm κ ℚ → C.Obj) (i : κ) :=
  MarkerAct M (axisInc i) X

abbrev AxisActions (M : MarkAlg) (X : Herm κ ℚ → C.Obj) :=
  ∀ i, AxisAction M X i

namespace AxisActions

variable {M : MarkAlg} {X Y : Herm κ ℚ → C.Obj}

def Commuting (x : AxisActions M X) : Prop :=
  ∀ i j a b, Commute (x i a) (x j b)

def Intertwine (x : AxisActions M X) (y : AxisActions M Y) (f : GOp X Y) : Prop :=
  ∀ i, (x i).Intertwine (y i) f

variable {x : AxisActions M X} {y : AxisActions M Y} {f : GOp X Y}

theorem Intertwine.comp {Z : Herm κ ℚ → C.Obj} {z : AxisActions M Z} {g : GOp Y Z}
    (hg : y.Intertwine z g) (hf : x.Intertwine y f) :
    x.Intertwine z (g ∘g f) :=
  fun i => (hg i).comp (hf i)

theorem intertwine_one : x.Intertwine x 1 :=
  fun i => (x i).intertwine_one

theorem Intertwine.inv (hf : x.Intertwine y f) (hi : f.Iso) :
    y.Intertwine x hi.inv :=
  fun i => (hf i).inv hi

theorem intertwine_lift {r : ∀ A, X A ⟶ₒ Y A} :
    x.Intertwine y (GOp.lift r) ↔
    ∀ i a A B, r B ∘ₒ (x i a).run A B = (y i a).run A B ∘ₒ r A :=
  forall_congr' (fun _ => MarkerAct.intertwine_lift)

theorem Commuting.intertwine (h : x.Commuting) (i a) : x.Intertwine x (x i a) :=
  fun j b => h i j a b

end AxisActions
end C07

namespace MarkerAct

open C07

variable {C : Stage} {κ : Type} [Finite κ] {M : MarkAlg} {X Y : Herm κ ℚ → C.Obj}
variable (m : MarkerAct M (.id _) X)

def axes : AxisActions M X := fun i => {
  op a := m (a.pad (axisEmb i))
  deg a := by simp [axisInc]
  one := by simp
  mul a b := by rw [MarkAlg.Lbl.mul_pad, m.mul]
  add h := m.add (h.pad _)
}

@[simp] theorem axes_apply (i a) : m.axes i a = m (a.pad (axisEmb i)) := rfl

theorem commuting_axes : m.axes.Commuting :=
  fun _ _ _ _ => m.commute _ _

variable {m}

theorem Linear.axes {K} (h : m.Linear K) (i : κ) : (m.axes i).Linear K := by
  intro r A
  rw [axes_apply, MarkAlg.Lbl.scalar_pad]
  exact h r A

theorem Commutes.axes {D : WallAct WallPos.weight X} (h : m.Commutes D) (i : κ) :
    (m.axes i).Commutes D :=
  fun _ _ => h _ _

theorem Intertwine.axes {m' : MarkerAct M (.id _) Y} {f : GOp X Y}
    (hf : m.Intertwine m' f) : m.axes.Intertwine m'.axes f :=
  fun _ _ => hf _

theorem Cover.axes (h : m.Cover) (i : κ) : (m.axes i).Cover := by
  intro a b p A pd
  apply h (p.pad (axisEmb i))
  simpa [axisInc] using pd

end MarkerAct
end OAI.NumberTheory.BSD
