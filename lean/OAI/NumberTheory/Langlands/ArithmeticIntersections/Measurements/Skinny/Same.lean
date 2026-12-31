module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pull
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.PortsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Full subcategory: heterogeneous arrow equality and interpretation of `send`

Used to restrict scenes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Ac

/-- Same objects and arrow. -/
inductive Same {C : Ac.{0}} : {X Y X' Y' : C} → Mor X Y → Mor X' Y' → Prop
  | refl {X Y} (f : Mor X Y) : Same f f

variable {C : Ac.{0}}
namespace Same

variable {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}

theorem eq {g : Mor X Y} (h : Same f g) : f = g := by cases h; rfl
theorem src (h : Same f g) : X = X' := by cases h; rfl
theorem tgt (h : Same f g) : Y = Y' := by cases h; rfl
theorem symm (h : Same f g) : Same g f := by cases h; exact .refl _
theorem trans {X'' Y'' : C} {k : Mor X'' Y''} (h : Same f g) (h' : Same g k) : Same f k := by
  cases h; exact h'

theorem add {f' : Mor X Y} {g' : Mor X' Y'}
    (h : Same f g) (k : Same f' g') : Same (f + f') (g + g') := by
  cases h; cases k; exact .refl _

theorem aid (e : X = X') : Same (aid X) (aid X') := by subst X'; exact .refl _

theorem seq {Z Z' : C} {f' : Mor Y Z} {g' : Mor Y' Z'}
    (h : Same f g) (k : Same f' g') : Same (f ≫ₐ f') (g ≫ₐ g') := by
  cases h; cases k; exact .refl _

variable [Tensor C]

theorem tensor {A B A' B' : C} {f' : Mor A B} {g' : Mor A' B'}
    (h : Same f g) (k : Same f' g') : Same (f ⊗ₐ f') (g ⊗ₐ g') := by
  cases h; cases k; exact .refl _

theorem braid (hx : X = X') (hy : Y = Y') :
    Same (tBraid X Y).hom (tBraid X' Y').hom := by
  cases hx; cases hy; exact .refl _

theorem assoc {Z Z' : C} (hx : X = X') (hy : Y = Y') (hz : Z = Z') :
    Same (tAssoc X Y Z).hom (tAssoc X' Y' Z').hom := by
  cases hx; cases hy; cases hz; exact .refl _

theorem lUnit (hx : X = X') :
    Same (tLUnit X).hom (tLUnit X').hom := by cases hx; exact .refl _

theorem rUnit (hx : X = X') :
    Same (tRUnit X).hom (tRUnit X').hom := by cases hx; exact .refl _

end Same

variable (P : FullSub C)

def lift {X Y : P.cat} {X' Y' : C} (hx : X.val = X') (hy : Y.val = Y')
    (f : Mor X' Y') : Mor X Y := by
  subst X' Y'
  exact f

theorem lift_same {X Y : P.cat} {X' Y' : C} (hx : X.val = X') (hy : Y.val = Y') (f : Mor X' Y') :
    Same (P.incl.map (lift P hx hy f)) f := by
  cases hx; cases hy; exact .refl _

variable [Tensor C] [P.MulClosed] [P.UnitClosed]

abbrev project (A : Ports P.cat) : Ports C := A.send P.inclT 1

open Rotor

/-- The identification used by `send` is just identity. -/
theorem joint_same (A : Ports P.cat) :
    Same (joint P.inclT A).hom (aid A.obj.val) ∧ Same (joint P.inclT A).inv (aid A.obj.val) := by
  induction A using Ports.induction with
  | one => exact ⟨.refl _, .refl _⟩
  | leaf => exact ⟨.refl _, .refl _⟩
  | pair A B ha hb =>
    change
      Same ((joint P.inclT A).hom ⊗ₐ (joint P.inclT B).hom ≫ₐ aid _) (aid _) ∧
      Same (aid _ ≫ₐ (joint P.inclT A).inv ⊗ₐ (joint P.inclT B).inv) (aid _)
    constructor
    · simpa using! ha.1.tensor hb.1
    · simpa using! ha.2.tensor hb.2

theorem obj_eq {A : Ports P.cat} {A' : Ports C} (h : project P A = A') : A.obj.val = A'.obj := by
  subst A'; exact (joint_same P A).1.src.symm

theorem send_same (A B : Ports P.cat) (f : Mor A.obj B.obj) :
    Same (send P.inclT A B f) (P.incl.map f) := by
  have := (joint_same P A).1.seq
    ((Same.refl (P.incl.map f)).seq (joint_same P B).2)
  change Same _ (aid (P.incl A.obj) ≫ₐ P.incl.map f ≫ₐ aid (P.incl B.obj)) at this
  simpa using! this

theorem runs {A B : Ports P.cat} {A' B' : Ports C} (ha : project P A = A') (hb : project P B = B')
    {f : Mor A.obj B.obj} {f' : Mor A'.obj B'.obj}
    (hf : Same (P.incl.map f) f') (r : Runs A B f) :
    Runs A' B' f' := by
  subst A' B'
  rw [← ((send_same P _ _ _).trans hf).eq]
  exact r.send P.inclT 1

/-- Port lift on full-subcategory wires. -/
abbrev ports (A : Ports C) (h : A.Good P.mem) : Ports P.cat :=
  ⟨A.shape, Ports.vectors _ (fun i => ⟨_, h i⟩), A.time, A.color⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem project_ports (A : Ports C) (h : A.Good P.mem) :
    project P (ports P A h) = A := by
  simp only [project, Ports.send, ports, Ports.vectors_eq, one_mul]
  rfl

abbrev liftArrow {A B : Ports C} (ha : A.Good P.mem) (hb : B.Good P.mem) :
    Mor A.obj B.obj → Mor (ports P A ha).obj (ports P B hb).obj :=
  lift P (obj_eq P (project_ports P _ ha)) (obj_eq P (project_ports P _ hb))

theorem liftArrow_same {A B : Ports C} (ha : A.Good P.mem) (hb : B.Good P.mem)
    (f : Mor A.obj B.obj) :
    Same (P.incl.map (liftArrow P ha hb f)) f := lift_same P _ _ f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Skinny
