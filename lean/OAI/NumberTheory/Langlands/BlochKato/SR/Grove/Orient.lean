module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Caloric
public import OAI.NumberTheory.Langlands.PairBasic

/-!
# Reflection of a Grove

Small interface to work with both orientations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Filter
open scoped Topology

open Cal

variable {κ : Type} {E : κ → Type} {G : Grove E}

namespace Grove

abbrev flip (G : Grove E) : Grove E := { G with d := fun a => (G.d a).swap }

/-- Orient a Grove retaining definitionally the underlying spaces. -/
abbrev orient (G : Grove E) (o : Bool) : Grove E :=
  {G with d := fun a => if o then (G.d a).swap else G.d a}

lemma orient_false (G : Grove E) : G.orient false = G := rfl

lemma orient_true (G : Grove E) : G.orient true = G.flip := rfl

lemma flip_orient (G : Grove E) (o) : (G.orient o).flip = G.orient (!o) := by cases o <;> rfl

lemma flip_side (G : Grove E) (a : Rack E) (i) :
    side (G.flip.d a) i = side (G.d a) (!i) := by cases i <;> rfl

lemma flip_dom (G : Grove E) (a : Rack E) : (G.flip.d a).dom = (G.d a).dom :=
  Set.inter_comm _ _

lemma Law.flip (h : G.Law) : G.flip.Law where
  n_pos := h.n_pos
  chart := h.chart
  ins_o := h.ins_o
  ins_good _ _ _ := by rw [flip_side,flip_side]; exact h.ins_good _ _ _
  assoc := h.assoc
  drop_ins := h.drop_ins
  drop_le := h.drop_le
  drop_good _ _ := by rw [flip_side,flip_side]; exact h.drop_good _ _
  drop_square := h.drop_square

lemma Ready.flip (h : G.Ready) : G.flip.Ready :=
  ⟨h.toLaw.flip, fun _ => by rw [flip_dom]; exact h.dense _⟩

lemma Capped.flip {C} (h : G.Capped C) : G.flip.Capped C where
  reserve a := (h.reserve a).swap
  mem _ := by rw [flip_dom]; exact h.mem _
  zero _ _ := by rw [flip_side]; exact h.zero ..
  upper _ _ := by rw [flip_side]; exact fun e => h.upper _ _ e

def Heat.flip (F : G.Heat) : G.flip.Heat := ⟨F.warm⟩

lemma Heat.Law.flip {F : G.Heat} {R} (h : F.Law R) : F.flip.Law R :=
  ⟨h.iso,h.move,by intro a i; rw [flip_side]; exact h.raises a (!i),h.split⟩

end Grove

end OAI.NumberTheory.Langlands.BlochKato.SR
