module

public import OAI.NumberTheory.BSD.C06.Split.Triangle
public import OAI.NumberTheory.BSD.C08.Slot.Label
public import OAI.NumberTheory.BSD.Cat.Interchange
import OAI.NumberTheory.BSD.C08.Slot.Pair
import OAI.NumberTheory.BSD.C08.Slot.CoreProof

/-!
# Slot actions on triangles

Including padding formulas.
-/

public section
noncomputable section

open OAI.NumberTheory.BSD OAI.NumberTheory.ShaFiniteness Stage

variable {C : Stage} [C.Full] [C.Tensor] [C.TensorVol]
variable {X Y Z X' Y' Z' : C.Obj}

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
variable {α : Type*} [MeasurableSpace α]

theorem label_tens_left (p : Slot X X') (q : Slot Y Y') (x : Label X.Cut α) :
    (p.tens q).label (x.left Y) = (p.label x).left Y' := by
  rw [← left_label, ← comp_label, tens_comp_left, comp_label, left_label]

theorem label_tens_right (p : Slot X X') (q : Slot Y Y') (y : Label Y.Cut α) :
    (p.tens q).label (y.right X) = (q.label y).right X' := by
  rw [← right_label, ← comp_label, tens_comp_right, comp_label, right_label]

theorem label_tens_edge12 (p : Slot X X') (q : Slot Y Y') (r : Slot Z Z')
    (x : Label (X ⊗ₒ Y).Cut α) :
    ((p.tens q).tens r).label (x.edge12 Z) = ((p.tens q).label x).edge12 Z' :=
  label_tens_left ..

theorem label_tens_edge23 (p : Slot X X') (q : Slot Y Y') (r : Slot Z Z')
    (y : Label (Y ⊗ₒ Z).Cut α) :
    ((p.tens q).tens r).label (y.edge23 X) = ((q.tens r).label y).edge23 X' := by
  rw [← edge23_label, ← comp_label, tens_comp_edge23, comp_label, edge23_label]

theorem label_tens_edge13 (p : Slot X X') (q : Slot Y Y') (r : Slot Z Z')
    (z : Label (X ⊗ₒ Z).Cut α) :
    ((p.tens q).tens r).label (z.edge13 Y) = ((p.tens r).label z).edge13 Y' := by
  rw [← edge13_label, ← comp_label, tens_comp_edge13, comp_label, edge13_label]

theorem left_tens_left_label (x : Label (X ⊗ₒ Y).Cut α) (P Q : C.Obj) :
    ((left X P).tens (left Y Q)).label x =
      (x.left (P ⊗ₒ Q)).iso (X.interchange Y P Q) := by
  rw [← iso_interchange_comp_left, comp_label, iso_label, left_label]

theorem left_tens_id_label (x : Label (X ⊗ₒ Y).Cut α) (P : C.Obj) :
    ((left X P).tens (Slot.id Y)).label x = x.edge13 P := by
  have h : (left X P).tens (Slot.id Y) = edge13 X P Y := by
    apply ext_lr <;> simp
  rw [h, edge13_label]

theorem id_tens_left_label (x : Label (X ⊗ₒ Y).Cut α) (P : C.Obj) :
    ((Slot.id X).tens (left Y P)).label x = (x.left P).iso (X.assoc Y P) := by
  have h : (Slot.id X).tens (left Y P) = (iso (X.assoc Y P)).comp (left ..) := by
    apply ext_lr <;> simp
  rw [h, comp_label, iso_label, left_label]

end OAI.NumberTheory.ShaFiniteness.Stage.Slot

namespace OAI.NumberTheory.BSD.Label

variable {K : Type*} [Group K] [MeasurableSpace K]
variable [StandardBorelSpace K] [MeasurableMul₂ K]

theorem MulRel.slot {x y z : Label X.Cut K} (h : MulRel x y z) (p : Slot X X') :
    MulRel (p.label x) (p.label y) (p.label z) :=
  (p.rel_label x).mulRel (p.rel_label y) (p.rel_label z) h

variable {u : Label (X ⊗ₒ Y).Cut K} {v : Label (Y ⊗ₒ Z).Cut K} {w : Label (X ⊗ₒ Z).Cut K}
variable {a : Label (X ⊗ₒ X).Cut K}

theorem Triangle.slot (h : Triangle u v w) (p : Slot X X') (q : Slot Y Y') (r : Slot Z Z') :
    Triangle ((p.tens q).label u) ((q.tens r).label v) ((p.tens r).label w) := by
  simpa only [Triangle, Slot.label_tens_edge12, Slot.label_tens_edge23, Slot.label_tens_edge13]
    using h.mulRel.slot ((p.tens q).tens r)

theorem IsCocycle.slot (h : a.IsCocycle) (p : Slot X X') :
    ((p.tens p).label a).IsCocycle :=
  h.triangle.slot p p p

variable [MeasurableInv K]

theorem coboundary_slot (x : Label X.Cut K) (p : Slot X X') :
    (p.label x).coboundary = (p.tens p).label x.coboundary := by
  rw [coboundary_eq_iff]
  simpa only [Slot.label_tens_left, Slot.label_tens_right]
    using ((coboundary_eq_iff x).mp rfl).slot (p.tens p)

theorem IsSplit.slot (h : a.IsSplit) (p : Slot X X') :
    ((p.tens p).label a).IsSplit := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨_,x.coboundary_slot p⟩

end OAI.NumberTheory.BSD.Label
